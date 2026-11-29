"""Carry-sensitive integer fibres, exact energy and a common-step fixture."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial


def balanced_ternary(d, q):
    chain = [0]
    for j in range(d):
        chain += [x + 3**j for x in chain]
    L = 1 + max(chain)//q
    classes = [sorted(x//q for x in chain if x % q == i) for i in range(q)]
    cap = min(map(len, classes))
    return L, [s[:cap] for s in classes]


def check(L, fibres, p):
    q = len(fibres)
    assert q % 2 and p > 2*L and all(p % d for d in range(2, int(p**0.5)+1))
    A = {q*u+i for i, f in enumerate(fibres) for u in f}
    assert all(2*y-x not in A for x in A for y in A if x < y)
    delta = F(len(A), q*L)
    assert all(F(len(f), L) == delta for f in fibres)
    energies = F(0)
    forcing = F(0)
    carries = Counter()
    envelope = {c: sum(0 <= u+w+c < 2*L and (u+w+c) % 2 == 0
                       for u, w in product(range(L), repeat=2)) for c in (-1, 0, 1)}
    assert all(2*t >= L*L-1 for t in envelope.values())
    for i, f in enumerate(fibres):
        for k, g in enumerate(fibres):
            j = (i+k)*pow(2, -1, q) % q
            c = (i+k-2*j)//q
            ar, ak, aj = [F(len(fibres[h]), p) for h in (i, k, j)]
            sums = Counter((u+w) % p for u in f for w in g)
            energy = F(sum(v*v for v in sums.values()), p**3) - (ar*ak)**2
            energies += energy
            if i != k:
                assert all((2*v-c) % p not in sums for v in fibres[j])
                assert energy >= (ar*ak)**2 * aj/(1-aj)
                forcing += (ar*ak)**2 * aj/(1-aj)
                carries[c] += 1
    assert energies >= forcing > 0 and set(carries) == {-1, 0, 1}
    # Certify the same balanced Fourier mode in every fibre using exact rational
    # Taylor bounds. 333/106 < pi < 355/113 and the cosine is 1-Lipschitz.
    cosines = []
    for x in range(L):
        k = 2*x % p
        angle = F(2*min(k, p-k), p) * F(355, 113)
        cosines.append(sum((-1)**j * angle**(2*j) / factorial(2*j) for j in range(9)))
    error = F(355, 113)-F(333, 106) + F(4**17, factorial(17))
    for f in fibres:
        balanced_real = sum((int(x in f)-delta)*c for x, c in enumerate(cosines))/L
        assert abs(balanced_real)-error > F(1, 30)
    # A shared step s and length giving improvements across every fibre.
    length = L//5
    options = []
    for s in range(1, (L-1)//(length-1)+1):
        top = []
        starts = []
        for f in fibres:
            hits, start = max((sum(u+j*s in f for j in range(length)), u)
                              for u in range(L-(length-1)*s))
            top.append(hits)
            starts.append(start)
        options.append((min(top), sum(top), s, top, starts))
    least, _, s, hits, starts = max(options)
    assert F(least, length) > delta + delta**2/10_000 and length > 2 and s > 1
    assert len(set(starts)) > 1
    common = range(32, 51, 2)
    together = [sum(u in f for u in common) for f in fibres]
    assert together == [3, 3, 3, 3, 3, 4, 2]
    assert min(F(x, len(common)) for x in together) > delta + delta**2/10_000
    assert F(sum(together), q*len(common)) == F(3, 10)
    assert F(1, 400)-F(9, 10_000) == F(1, 625)
    assert 76_800*625 == 48_000_000
    print("N, count, density:", q*L, len(A), delta)
    print("ordered cross-fibre carries:", dict(sorted(carries.items())))
    print("exact raw common spectral energy vs forcing:", energies/q**2, forcing/q**2)
    print("all seven interval-balanced real coefficients at frequency 2 exceed 1/30 in magnitude")
    print("simultaneous progressions: physical step", q*s, "length", length,
          "counts", hits, "fibre start parameters", starts)
    print("same fine progression 32,34,...,50: row counts", together, "grid density 3/10")


if __name__ == "__main__":
    L, fibres = balanced_ternary(6, 7)
    check(L, fibres, 107)
