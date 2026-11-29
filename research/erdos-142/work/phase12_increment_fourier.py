"""Check the one-square conditioning formula on arbitrary affine-invariant moments.

Only Boolean reduction, vanishing on AP triples, and fixed-cardinality equalities
are used. All arithmetic is integer arithmetic in Z[zeta_p], including the phases.
"""
from collections import Counter, defaultdict
from itertools import permutations
from math import isqrt
from sys import argv


def triple_type(points, p):
    s = sorted(set(points))
    if len(s) < 3:
        return len(s)-2  # singleton=-1, pair=0
    return min((z-x)*pow(y-x,-1,p) % p for x,y,z in permutations(s))


def verify(p):
    assert p > 2 and all(p % d for d in range(2,isqrt(p)+1))
    # No arbitrary triple moments if all triples are APs; singleton and pair
    # cardinality relations alone remain. Use primes where free triples exist.
    classes = {(x,y):triple_type((0,x,y),p) for x in range(p) for y in range(p)}
    ap = classes[1,2]
    mult = Counter(classes[1,t] for t in range(2,p) if classes[1,t] != ap)
    assert mult
    anchor = min(mult)
    phases = tuple(range(p))
    # Fourier square scaled by 4 p^2: two cosine factors become integer signs.
    for j in range(p):
        C = defaultdict(lambda: [0]*p)
        D = defaultdict(lambda: [0]*p)
        for x in phases:
            for y in phases:
                kind = classes[(x-j)%p,(y-j)%p]
                dkind = -1 if x == y else 0
                for e in (x+y,x-y,-x+y,-x-y):
                    if kind != ap:
                        C[kind][e%p] += 1
                    D[dkind][e%p] += 1
        # Equality of cyclotomic values is equality modulo 1+z+...+z^(p-1).
        for h in C.values():
            h[:] = [v-h[-1] for v in h]
        for o,m in mult.items():
            assert all(mult[anchor]*a == m*b for a,b in zip(C[o], C[anchor]))
        # The sole surviving combination of triple moments is determined by
        # sum_{t distinct} L(X_0 X_1 X_t) = (K-2) L(X_0 X_1).
        for K in range(1,p):
            # All expectations scaled by p(p-1) times the orbit multiplicity.
            m1, m2 = K*(p-1), K*(K-1)
            numer = [mult[anchor]*(m1*C[-1][s] + m2*C[0][s]) +
                     (K-2)*m2*C[anchor][s] for s in phases]
            denom = [mult[anchor]*(m1*D[-1][s]+m2*D[0][s]) for s in phases]
            diff = [2*p*(p-K)*numer[s] - 2*K*(p-K)*denom[s] -
                    (p-K*K)*(denom[(s-2*j)%p]+denom[(s+2*j)%p]) for s in phases]
            assert all(v==diff[0] for v in diff)
    print(f'p={p}: verified every site, all {p-1} nondegenerate cardinalities, '
          f'{len(mult)} free triple orbits')


if __name__ == '__main__':
    for prime in map(int, argv[1:] or (7,11,13,17,19,23,29,31,37)):
        verify(prime)
