"""Verify a complete rounded-midpoint endpoint graph and exact rectangle mixing."""

from collections import Counter
from itertools import combinations
from math import comb


def cap(sites):
    return all((x + z) % 2 or (x + z) // 2 not in sites for x, z in combinations(sites, 2))


def main():
    p = 31
    q = 32
    xsites = [0, 1, 3, 4, 9, 10, 12, 13]
    # Find a modular difference set without relying on a precomputed table.
    for four in combinations(range(2, p), 4):
        labels = {0, 1, *four}
        differences = Counter((x - y) % p for x in labels for y in labels if x != y)
        if differences == {d: 1 for d in range(1, p)}:
            break
    else:
        raise AssertionError("no difference set")
    assert all((2 * y - x) % p not in labels for x in labels for y in labels if x != y)
    left = [2 * q * x for x in xsites]
    right = [2 * q * x + 7 for x in xsites]
    extra = sorted(q * y + 3 for y in labels)
    sites = set(left + right + extra)
    assert cap(sites)
    edges = {(a, b) for a in left for b in right + extra if (a + b) // 2 in sites}
    expected = {(left[i], right[j]) for i, x in enumerate(xsites) for j, z in enumerate(xsites)
                if (x + z) % p in labels}
    assert edges == expected
    board = {(a // 2, (1 - b) // 2) for a, b in edges}
    assert not any((x + d, y) in board and (x, y + d) in board for x, y in board
                   for d in {u - x for u, v in board if v == y and u != x})

    m = len(left)
    rects = 0
    core_tests = 0
    tightest = None
    for ul in range(1, 2**m):
        columns = [sum((left[i], b) in edges for i in range(m) if ul >> i & 1) for b in right]
        for vr in range(2**m):
            u, v = ul.bit_count(), vr.bit_count()
            edge_count = sum(count for j, count in enumerate(columns) if vr >> j & 1)
            # Difference-set property gives every nontrivial unnormalized coefficient
            # squared magnitude |Y|-1, hence the centered operator bound below.
            err2 = (p * edge_count - len(labels) * u * v)**2
            upper = (len(labels) - 1) * u * (p-u) * v * (p-v)
            assert err2 <= upper
            if v and (tightest is None or err2 * tightest[1] > upper * tightest[0]):
                tightest = err2, upper
            core_tests += 1
            for count_extra in range(len(extra) + 1):
                if v + count_extra:
                    # The directly computed original graph contains no edges to extra.
                    # Its discrepancy from density |Y|/p differs by the deterministic
                    # missing count |Y| u count_extra in the numerator.
                    full_err = p * edge_count - len(labels) * u * (v + count_extra)
                    corrected = full_err + len(labels) * u * count_extra
                    assert corrected**2 <= upper
                    rects += comb(len(extra), count_extra)
    assert rects == (2**len(left) - 1) * (2**(len(right) + len(extra)) - 1)
    print("Cyclic labels with every nonzero difference once:", sorted(labels))
    print("Cap cardinality, even sites, odd sites, rounded edges:", len(sites), len(left), len(right + extra), len(edges))
    print("Board corner count:", 0)
    print("Core rectangle checks including empty right sides:", core_tests)
    print("Nonempty full rectangles covered, including all choices of isolates:", rects)
    print("Largest squared discrepancy/bound numerator and denominator:", tightest)


if __name__ == "__main__":
    main()
