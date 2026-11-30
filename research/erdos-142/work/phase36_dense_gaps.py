"""Exact checks for the moving radius window and the finite deletion inequality."""
from fractions import Fraction as Q
from itertools import pairwise
from math import ceil


def check_radius_window(m, dimension):
    # Changes of membership in [a, 2*a] occur only at j/2 or j.
    radii = range(1, m)
    endpoints = sorted({Q(0), *map(Q, radii), *(Q(j, 2) for j in radii)})
    samples = set(endpoints) | {(left + right) / 2 for left, right in pairwise(endpoints)}
    maximum = Q(0)
    for a in samples:
        contained = [j for j in radii if a <= j <= 2 * a]
        weight = sum((Q(1, j**dimension) for j in contained), Q(0))
        if contained:
            k = max(1, ceil(a))
            assert min(contained) >= k and max(contained) <= 2*k
        assert weight <= 2
        maximum = max(maximum, weight)
    return maximum


def check_deletion(m, sites, height, u):
    occupied = set(sites)
    values = [height(x) for x in occupied]
    span = max(values) - min(values)
    assert m >= 16 and m*m > 32*(2*Q(span)/u + 1)
    low = [(x, j) for x in sorted(occupied)
           for j in range(1, min(x, m-1-x)+1)
           if x-j in occupied and x+j in occupied
           and height(x-j)+height(x+j)-2*height(x) <= u]
    middles = {x for x, _ in low}
    remaining = occupied - middles
    offset = min(values)
    rounded = {x: (2*(height(x)-offset)) // u for x in remaining}
    for x in remaining:
        for j in range(1, min(x, m-1-x)+1):
            if x-j in remaining and x+j in remaining:
                assert rounded[x-j]+rounded[x+j]-2*rounded[x] >= 1
    holes = m - len(occupied)
    assert 32*(holes + len(middles)) > m
    return holes, len(middles), len(low)


def main():
    for m in [16, 32, 64, 128]:
        weights = [check_radius_window(m, d) for d in (1,2,3)]
        print("radius window", m, "exact maximum weight in dimensions 1,2,3:", *weights)
    for m in [31,64,97,128]:
        patterns = [
            ("full", set(range(m))),
            ("periodic", {x for x in range(m) if x % 47 != 11}),
            ("irregular", {x for x in range(m) if (x*x+3*x+7) % 101 > 3}),
        ]
        for name, sites in patterns:
            h = lambda x: Q((2*x-m+1)**2, 8) + Q((17*x*x+3) % 43,11)
            # The certificate's range condition fixes which thresholds are tested.
            r = max(h(x) for x in sites) - min(h(x) for x in sites)
            u = 1 + Q(65) * r / (m*m-32)
            print("finite deletion", m, name, "holes/middles/rows:",
                  *check_deletion(m, sites, h, u))


if __name__ == "__main__":
    main()

