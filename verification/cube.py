"""Independent enumeration of fixed-frame red surface patterns for MO 311875.

Uses physical cell coordinates, sets of crossing rods on seams, and separate
integer coefficients for the short and handedness grades. Python standard library.
"""
from collections import Counter, defaultdict
from itertools import permutations, product


def local_covers():
    cells = frozenset(product(range(3), repeat=3))
    through = defaultdict(list)
    for long, medium, short in permutations(range(3)):
        for m, t in product(range(3), repeat=2):
            footprint = frozenset(
                cell for cell in cells
                if cell[short] == t and m <= cell[medium] < m + 2
            )
            crossing = (medium, long, t) if m == 2 else None
            short_score = (1 if m == 2 else 2) if t == 0 else 0
            corner_positive = (m == t == 0 and (long, medium, short) in
                               ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
            piece = (footprint, crossing, short_score, corner_positive)
            for cell in footprint:
                through[cell].append(piece)

    def tile(free, used):
        if not free:
            seams = [[] for _ in range(3)]
            for _, crossing, _, _ in used:
                if crossing is not None:
                    axis, long, t = crossing
                    seams[axis].append((long, t))
            yield (
                tuple(tuple(sorted(seam)) for seam in seams),
                sum(piece[2] for piece in used) - 2,
                sum(piece[3] for piece in used),
            )
            return
        # Select the cell with the fewest currently admissible fragments.
        choices = min(([p for p in through[c] if p[0] <= free] for c in free), key=len)
        for piece in choices:
            yield from tile(free - piece[0], used + (piece,))

    return list(tile(cells, ()))


def count_patterns(covers):
    # Group each ordered pair of x-adjacent octants by its two y and two z seams.
    columns = defaultdict(lambda: defaultdict(Counter))
    for (seam0, s0, h0), (seam1, s1, h1) in product(covers, repeat=2):
        if seam0[0] == seam1[0]:
            ys = (seam0[1], seam1[1])
            zs = (seam0[2], seam1[2])
            columns[ys][zs][s0+s1, h0+1-h1] += 1

    # Combine rows with the same y seams. The second x-pair has opposite parity.
    slabs = defaultdict(Counter)
    for matching_columns in columns.values():
        for (z0, counts0), (z1, counts1) in product(matching_columns.items(), repeat=2):
            out = slabs[z0, z1]
            for (s0, h0), n0 in counts0.items():
                for (s1, h1), n1 in counts1.items():
                    if s0 + s1 <= 8:
                        out[s0 + s1, h0 + 2 - h1] += n0 * n1

    # The second four-octant slab has opposite parity. If its unreflected
    # hand score is k, its true score is 4-k, so global hand=4 iff k=h.
    total = sum(
        count * same_seams[8 - score, hand]
        for same_seams in slabs.values()
        for (score, hand), count in same_seams.items()
    )
    return total, sum(len(row) for row in columns.values()), sum(bool(counts) for counts in slabs.values())


if __name__ == "__main__":
    covers = local_covers()
    local_grades = Counter((score + 2, hand) for _, score, hand in covers)
    print("Local covers:", len(covers))
    print("Local (doubled short, positive hand) histogram:", sorted(local_grades.items()))
    print("Seam counts per axis:", [len({seams[a] for seams, _, _ in covers}) for a in range(3)])
    total, columns, slabs = count_patterns(covers)
    print("Occupied two-octant seam keys:", columns)
    print("Occupied four-octant seam keys:", slabs)
    print("Fixed-frame all-red patterns:", total)
