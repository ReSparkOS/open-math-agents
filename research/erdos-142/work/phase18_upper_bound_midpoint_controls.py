"""Finite controls for an occupied-midpoint test and averaging on subspaces."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def midpoint_control():
    weights = (1, 3, 4, 12)
    sets = [
        sorted(sum(combo) for size in range(parity, 5, 2)
               for combo in combinations(weights, size))
        for parity in (0, 1)
    ]
    for points in sets:
        assert len(set(points)) == len(points) == 8
    for modulus in (None, 37):
        def residue(value):
            return value if modulus is None else value % modulus
        histograms = []
        progressions = []
        for points in sets:
            counts = Counter(residue(x + z) for x, z in combinations(points, 2))
            full_counts = Counter(residue(x + z) for x in points for z in points)
            for y in range(modulus or (max(points) + 1)):
                assert full_counts[residue(2 * y)] % 2 == (y in points)
            histograms.append(counts)
            progressions.append([(x, y, z) for x, z in combinations(points, 2)
                                 for y in points if residue(x + z - 2 * y) == 0])
        assert histograms[0] == histograms[1] and sum(histograms[0].values()) == 28
        assert progressions == [[], [(4, 8, 12), (8, 12, 16)]]
        print(modulus or "integers", "proper progressions", progressions)


def subspaces(vectors, zero):
    found = {frozenset([zero])}
    pending = list(found)
    while pending:
        space = pending.pop()
        yield space
        for outside in vectors:
            if outside in space:
                continue
            enlarged = frozenset(tuple((a + j * b) % 3 for a, b in zip(v, outside))
                                 for v in space for j in range(3))
            if enlarged not in found:
                found.add(enlarged)
                pending.append(enlarged)


def rank_control(n):
    vectors = list(product(range(3), repeat=n))
    cap = set(product(range(2), repeat=n))
    overlaps = {
        t: sum(tuple((a + b) % 3 for a, b in zip(x, t)) in cap for x in cap)
        for t in vectors
    }
    best = {}
    number = 0
    for space in subspaces(vectors, (0,) * n):
        number += 1
        average = Fraction(sum(overlaps[t] for t in space), len(cap) * len(space))
        best[len(space)] = max(average, best.get(len(space), 0))
    expected = {3**j: Fraction(2, 3)**j for j in range(n + 1)}
    assert best == expected
    print("dimension", n, "subspaces", number, "peak fractions",
          [str(best[size]) for size in sorted(best)])


if __name__ == "__main__":
    midpoint_control()
    for dimension in range(1, 5):
        rank_control(dimension)
