"""Finite-field verification of the rooted positive-square cancellation obstruction."""

from collections import Counter
from itertools import combinations, permutations, product


def normals(p):
    nonzero = range(1, p)
    # Normalize the first nonzero intercept to one; e is the ratio of intercepts.
    for r, s, e in product(nonzero, repeat=3):
        root = (e*(r-1)-(s-1)) % p
        arm = [(-r*e) % p, e, s, p-1]
        opposite = Counter(arm) == Counter((-x) % p for x in arm)
        same = r == s and e == 1
        inverse = r*s % p == 1 and (r*e+1) % p == 0
        assert (root == 0 and opposite) == (r == s == 1 or same or inverse)
        equal_type = root == 0 and opposite and set(arm) == {1, p-1}
        assert equal_type == (r in {1, p-1} and (same or inverse))
    for r, s in product(range(2, p), repeat=2):
        loc = [(0, 0), (1, 0), (r, 0), (0, 1), (0, s)]
        lines = []
        for i, j, k in combinations(range(5), 3):
            (a, b), (c, d), (e, f) = [loc[t] for t in (i, j, k)]
            if ((c-a)*(f-b)-(d-b)*(e-a)) % p == 0:
                lines.append((i, j, k))
        assert lines == [(0, 1, 2), (0, 3, 4)]


def multiplicity(assigned, l, m, p):
    x, y, z, u, v = assigned
    r, b = l
    s, e = m
    A = (z-r*y+(r-1)*x) % p
    B = (v-s*u+(s-1)*x) % p
    if b % p:
        scale = A * pow(b, -1, p) % p
    elif e % p:
        scale = B * pow(e, -1, p) % p
    else:
        return (p-1) if A == B == 0 else 0
    return int(scale != 0 and A == b*scale % p and B == e*scale % p)


def diagonal_example(features, p):
    first = next(iter(features))
    r, b = first
    for t, u in combinations(range(1, 32), 2):
        sites = (0, t, (r*t+b) % p, u, (r*u+b) % p)
        if len(set(sites)) != 5:
            continue
        if any((x+z-2*y) % p == 0 for x, y, z in permutations(sites, 3)):
            continue
        parts = Counter()
        for assigned in permutations(sites):
            for l, m in product(features, repeat=2):
                k = multiplicity(assigned, l, m, p)
                if k:
                    parts[l, m] += k*features[l]*features[m]
        if parts[first, first] and all(l == m for (l, m) in parts):
            assert all(v > 0 for v in parts.values())
            return sites, sum(parts.values())
    raise AssertionError("Expected a legal diagonal isolated from every cross term")


if __name__ == "__main__":
    for prime in (11, 17, 23, 31, 43):
        normals(prime)
    prime = 10007
    assert all(prime % n for n in range(2, 101))
    for features in (
        {(1, 1): 2, (1, 2): -1, (-1, 3): 1, (2, 1): 1, (2, -1): -2},
        {(2, 1): -1, (3, 2): 3, (4, 3): 1, (3, 0): 4},
        {(3, 0): -3, (4, 0): 2, (5, 0): 1},
    ):
        assert prime > 120*len(features)**2+41
        print("isolated legal tuple, positive coefficient numerator:", diagonal_example(features, prime))
