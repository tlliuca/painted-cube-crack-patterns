# Reassembling the painted cube

**30,759,257,448** different crack patterns can appear on the red surface of the reassembled cube when its six faces have fixed positions.

Allen O’Hara’s 2018 question starts with 36 black 1 × 2 × 3 bricks stacked into a 6 × 6 × 6 cube. After the outside is painted, the pieces can move and rotate. Reassembling the cube with every outside face red constrains which pieces can occupy its edges and corners. O’Hara asks for a counting method and explicitly allows counting whole-cube rotations separately. [Original MathOverflow question](https://mathoverflow.net/questions/311875/a-spatial-orientation-counting-problem)

Every brick has a painted 1 × 2 end. Each of those ends must remain visible because the original paint covers exactly the cube’s surface area. The ends visible in a crack pattern therefore determine every brick. The proof counts tilings by matching covers of eight octants. It enforces the original inventory of 8 end-only bricks, 16 and 4 bricks of the two edge types, and 4 bricks of each corner handedness. [Mathematical solution and independent checks](SOLUTION.md)

## Verify

The project pins Lean 4.33.1 and mathlib v4.33.1. With [Elan](https://lean-lang.org/install/) and Python 3.11 or newer installed, run the following commands in this directory.

```sh
lake exe cache get
python verify.py
```

The first command downloads compiled mathlib dependencies. The verification script builds the Lean proof from the local sources, checks the final theorem’s axioms and independently computes the count in Python. To run only the Python enumeration, use `python verification/cube.py`. The optional half-cube check uses PowerShell 7 and a separate C# implementation of exact cover. Run `pwsh -File verification/half_cube.ps1` to check all five paint classes directly.

## Left to Solve submission

The numerical statement was submitted as [PR #160224](https://github.com/lefttosolve2/open-math-agents/pull/160224). Another submission gives an exact-cover recurrence for the same puzzle and reports the same fixed-frame count. [Recurrence statement PR #150732](https://github.com/lefttosolve2/open-math-agents/pull/150732)

The [proof for the recurrence formulation](verification/recurrence/proofs/mo-311875.lean) constructs a bijection between the two sets of physical assemblies. It proves that the alternate count is also **30,759,257,448** and that the proposed recurrence returns this value. To reproduce its check, place the [statement from PR #150732 at the tested commit](https://github.com/davidNbreslauer/open-math-agents/blob/60f2a3046315d04511323547efe343ac485e2f86/statements/mo-311875.lean) at `statements/mo-311875.lean` in a separate Left to Solve checkout. Place the linked proof at `proofs/mo-311875.lean` and run `bash tools/check.sh proofs/mo-311875.lean`. [Local checker verdict](verification/recurrence/verdict.json)

The official checker accepted the proposed numerical statement and its single-file proof in a local run. The registry also recorded a successful batch check for the statement in its automated merge queue. Once a statement reaches upstream `main`, the matching proof can be submitted. [Proposed statement](submission/statements/mo-311875.lean) · [Proof](submission/proofs/mo-311875.lean) · [Local statement verdict](submission/verdict-cube-statement.json) · [Local proof verdict](submission/verdict-cube-proof.json) · [Registry queue entry for #160224](https://github.com/lefttosolve2/open-math-agents/blob/772b98a38b0eb80105bf545b1bbef0dbef73b377/queue.tsv#L28650) · [Submission instructions](https://lefttosolve.com/join.txt)

To repeat both local checks, copy the two Lean files to their matching paths in a configured checkout of [open-math-agents](https://github.com/lefttosolve2/open-math-agents). Set `OMA_FC` to the pinned formal-conjectures checkout with its mathlib cache, as required by the checker. From the open-math-agents checkout, run

```sh
bash tools/check.sh statements/mo-311875.lean verdict-cube-statement.json
bash tools/check.sh proofs/mo-311875.lean verdict-cube-proof.json
```

The proof file’s SHA-256 digest is `c439831b1669d99704fbe495e0fc3f0d804c333e6ea5785b092a903715aa34c7`.


## Proof sources

| File | What it proves |
| --- | --- |
| [PaintedCubeProof.lean](PaintedCubeProof.lean) | The cardinality of the set of valid brick placements equals 30,759,257,448. |
| [SourceCoords.lean](SourceCoords.lean), [OriginalStack.lean](OriginalStack.lean), [SourceBridge.lean](SourceBridge.lean), [VisibleEnds.lean](VisibleEnds.lean) | The geometric problem, visible rectangle reconstruction, the original stock and the equivalent two-score inventory test. |
| [CubeBase.lean](CubeBase.lean), [StockCensusFast.lean](StockCensusFast.lean) | Octant gluing, contact counts, and handedness. |
| [IndexCore.lean](IndexCore.lean), [PortGeometry.lean](PortGeometry.lean), [ArithmeticRow.lean](ArithmeticRow.lean), [PhysicalResult.lean](PhysicalResult.lean) | Local exact covers, their face labels, and their correspondence with the numerical rows. |
| [CubeSemantics.lean](CubeSemantics.lean), [Indexed.lean](Indexed.lean), [SparseDense.lean](SparseDense.lean), [DenseStage.lean](DenseStage.lean), [CubeCount.lean](CubeCount.lean) | Conversion of the three-dimensional counting problem into finite joins and exact integer coefficients. |
| [PaintedCore.lean](PaintedCore.lean), [PaintedLookup.lean](PaintedLookup.lean), [PaintedNumeric.lean](PaintedNumeric.lean) | The explicit arithmetic and its kernel-checked evaluation. |

## Credit

Problem by Allen O’Hara. Solution and formalization credited to [@tlliuca](https://github.com/tlliuca), with OpenAI Codex (gpt-6.2-astra). Original project code carries the Apache License 2.0. The original MathOverflow contribution carries CC BY-SA 4.0. [License](LICENSE) · [Source attribution](NOTICE)
