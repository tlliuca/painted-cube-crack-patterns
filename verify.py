"""Build the Lean theorem, audit its axioms, and verify the count independently."""

from pathlib import Path
import re
import os
import shutil
import tomllib
import subprocess

from verification.cube import count_patterns, local_covers


ROOT = Path(__file__).resolve().parent
THEOREM = "OMA.S_mo_311875.main"
EXPECTED = 30_759_257_448


def main():
    covers = local_covers()
    answer, columns, slabs = count_patterns(covers)
    if (len(covers), columns, slabs, answer) != (378, 2214, 9121, EXPECTED):
        raise SystemExit(f"Independent enumeration disagreed: {len(covers)}, {columns}, {slabs}, {answer}")
    print(f"Independent enumeration: {answer:,} patterns", flush=True)

    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("Install Elan so the pinned project's lake command is available.")
    # Lake can launch independent Lean compilers together. Build modules in the
    # dependency order from the project config to bound peak memory.
    with (ROOT / "lakefile.toml").open("rb") as config_file:
        modules = tomllib.load(config_file)["lean_lib"][0]["roots"]
    build_env = os.environ.copy()
    build_env.setdefault("LEAN_NUM_THREADS", "1")
    for module in modules:
        subprocess.run([lake, "build", f"+{module}:olean"], cwd=ROOT, env=build_env, check=True)
    audit = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=ROOT,
        input=f"import PaintedCubeProof\n#print axioms {THEOREM}\n",
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=True,
    )
    print(audit.stdout.strip())
    match = re.search(rf"'{re.escape(THEOREM)}' depends on axioms:\s*\[([^]]*)\]", audit.stdout)
    if match is None:
        raise SystemExit("The Lean axiom list could not be read.")
    actual = {name.strip() for name in match.group(1).split(",")}
    expected = {"propext", "Classical.choice", "Quot.sound"}
    if actual != expected:
        raise SystemExit(f"Unexpected Lean axioms: {sorted(actual)}")


if __name__ == "__main__":
    main()
