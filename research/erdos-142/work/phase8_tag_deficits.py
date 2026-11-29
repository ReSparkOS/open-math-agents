"""Enumerate sharp deficiency profiles on the affine plane of nine tags."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

TAGS = tuple(product(range(3), repeat=2))
LINES = sorted({tuple(sorted(TAGS.index(((x+i*a) % 3, (y+i*b) % 3))
                             for i in range(3)))
                for x,y in TAGS for a,b in ((1,0),(0,1),(1,1),(1,2))})


def weak_compositions(total, length):
    for bars in combinations(range(total+length-1), length-1):
        bounds = (-1, *bars, total+length-1)
        yield tuple(b-a-1 for a,b in zip(bounds, bounds[1:]))


def tags_by_cost(total):
    counts = Counter()
    for vector in weak_compositions(total, len(TAGS)):
        rows = [tuple(sorted(vector[i] for i in line)) for line in LINES]
        if min(map(sum, rows)) < 2:
            continue
        counts[tuple(sorted(vector)), rows.count((0,1,1)), rows.count((0,0,2))] += 1
    return counts


if __name__ == "__main__":
    assert len(LINES) == 12
    assert all(not tags_by_cost(total) for total in range(8))
    critical = tags_by_cost(8)
    for (profile, mixed_lines, double_lines), count in critical.items():
        print(profile, "lines of types 19/18/18 and 19/19/17:",
              mixed_lines, double_lines, "labelings:", count)
    assert critical == Counter({
        ((0,)+(1,)*8, 4, 0): 9,
        ((0,0)+(1,)*6+(2,), 6, 1): 36,
    })
    cap = Fraction(9*19-8, 21**2)
    print("unrestricted area bound", cap, "gap over 7/24", cap-Fraction(7,24))
