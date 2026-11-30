"""Exact checks for two coarse progression laws on a genuinely sparse integer grid."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


def marginals(law):
    assert sum(law.values()) == 1
    out = [Counter() for _ in range(3)]
    for t, v in law.items():
        assert t[0] != t[2] and t[0]+t[2] == 2*t[1]
        for j in range(3):
            out[j][t[j]] += v
    return out


def main():
    scale = 1_000_003
    E = [scale*x for x in (0, 4, 12, 18)]
    F = [scale*x for x in (24, 28, 34, 40)]
    R = sorted(set(E + F + [(x+y)//2 for x, y in product(E, F)]))
    M = len(R)
    independent = {(i, (i+k)//2, k): Q(1, 16) for i, k in product(E, F)}
    first, middle, last = marginals(independent)
    assert all(independent[i, (i+k)//2, k] == first[i]*last[k] for i, k in product(E, F))
    Kr = [M*max(nu.values()) for nu in (first, middle, last)]
    assert Kr == [Q(9, 2), Q(9, 4), Q(9, 2)]
    # Mix the product endpoint law with the uniform off-diagonal law. On
    # mean-zero endpoint functions its conditional matrix is -eps/3 times I.
    eps = Q(1, 1_000_000)
    perturbed = {}
    for a, i in enumerate(E):
        for b, k in enumerate(F):
            t = (i, (i+k)//2, k)
            perturbed[t] = (1-eps)/16 + (eps/12 if a != b else 0)
    left, center, right = marginals(perturbed)
    assert left == first and right == last
    for j in range(3):
        f = [int(k == j) - int(k == 3) for k in range(4)]
        for a, i in enumerate(E):
            pf = sum(perturbed[i,(i+k)//2,k]*f[b]/first[i] for b, k in enumerate(F))
            assert pf == -eps*f[a]/3
    ts = [(x, y, z) for x, y, z in product(R, repeat=3) if x != z and x+z == 2*y]
    all_ap = {t: Q(1, len(ts)) for t in ts}
    Ku = [M*max(nu.values()) for nu in marginals(all_ap)]
    kappa = Q(len(ts), M*M)
    assert len(ts) == 114 and kappa == Q(19, 54)
    assert Ku == [Q(30, 19), Q(42, 19), Q(30, 19)]
    assert max(Ku) <= 1/kappa

    digits = [0, 1, 3, 4, 9, 10, 12, 13]
    modulus = 47
    rows = {i: [modulus*t + (i//scale)**2 % modulus for t in digits] for i in R}
    stride = 2*max(R)+1
    occupied = {i + stride*u for i, row in rows.items() for u in row}
    assert len(occupied) == M*len(digits)
    assert all(2*y-x not in occupied for x, y in combinations(sorted(occupied), 2))

    # Normalize by the fine length L, as opposed to p: the lambda in the
    # Fourier bound then disappears. The two refinements retain every row.
    p, chi = 1321, 28
    assert all(p % d for d in range(2, isqrt(p)+1))
    assert modulus*chi == p-5
    ds = []
    for width in (14, 5, 2):
        L = width*modulus
        family = {i: [u for u in row if u < L] for i, row in rows.items()}
        counts = {len(row) for row in family.values()}
        assert len(counts) == 1 and 2*L < p
        count, = counts
        delta = Q(count, L)
        assert eps/3 <= delta**2/32
        ds.append(delta)
        # All chosen frequencies differ from a common phase by angle at
        # most 2*pi*5*last/p. The interval geometric sum is <=p/(2*chi).
        last_t = max(t for t in digits if t < width)
        lower = (count*(1-Q(44, 7)*5*last_t/p) - delta*Q(p, 2*chi))/L
        assert lower > delta/2
        print(f"fine length {L}: all {M} equal rows have density {delta};"
              f" certified shared balanced coefficient > {delta/2}")
    assert ds == [Q(4, 329), Q(4, 235), Q(1, 47)]
    assert all(d_next > d+d*d/72 for d, d_next in zip(ds, ds[1:]))
    print("ordinary coarse AP counts:", M, "rows,", len(ts), "triples; kappa", kappa)
    print("M times largest marginals: independent", Kr, "uniform over all triples", Ku)
    print("perturbed law: exact maximal endpoint correlation", eps/3,
          "largest midpoint marginal times M", M*max(center.values()))
    print("coarse ambient density", Q(M, 1+max(R)-min(R)))


if __name__ == "__main__":
    main()
