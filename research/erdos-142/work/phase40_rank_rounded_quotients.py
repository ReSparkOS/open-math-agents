"""Exact checks for rounded midpoint rows under translated integer quotients."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, lcm


def kappa(m):
    h = (m+1)//2
    return F(comb(h, 2) + comb(m+1-h, 2), comb(m+1, 2))


def widths(M, m):
    return [(M//j, F(m+1-j, comb(m+1, 2))) for j in range(1, m+1)]


def survival(q, d):
    return F(abs(q-2*(d % q)-1), q)


def direct(q, d):
    return F(sum((t-d)//q + (t+d+1)//q == 0 for t in range(q)), q)


@lru_cache(None)
def cap_subsets(support):
    rows = [(i,j,k) for i,j,k in combinations(range(len(support)),3)
            if support[i]+support[k] == 2*support[j]]
    forbidden = [(1<<i)|(1<<j)|(1<<k) for i,j,k in rows]
    return [mask for mask in range(1<<len(support))
            if not any(mask & bad == bad for bad in forbidden)]


@lru_cache(None)
def cost(weights):
    support = tuple(s for s, _ in weights)
    total = sum(w for _, w in weights)
    return total-max(sum(w for i, (_, w) in enumerate(weights) if mask >> i & 1)
                     for mask in cap_subsets(support))


def check_set(A, M, m):
    n = len(A)
    pairs = [(x, (x+z)//2, z) for x,z in combinations(A,2)
             if (z-x)%2 and (x+z)//2 in A]
    far = sum(z-x >= M for x,_,z in pairs)
    mean_hits = mean_weight = mean_cost = 0
    for q, prob in widths(M,m):
        for t in range(q):
            bins = Counter((x+t)//q for x in A)
            hits = 0
            for x,y,z in pairs:
                i,j,k = [(v+t)//q for v in (x,y,z)]
                hits += i < j < k and i+k == 2*j
            packed = sum(min(bins[i]*bins[j],bins[i]*bins[k],bins[j]*bins[k])
                         for i,j,k in combinations(sorted(bins),3) if i+k==2*j)
            exc = cost(tuple(sorted(bins.items())))
            assert hits <= packed and hits <= n*exc
            mean_hits += prob/q*hits
            mean_weight += prob/q*packed
            mean_cost += prob/q*exc
    assert mean_weight >= mean_hits >= kappa(m)*far
    assert kappa(m)*far <= n*mean_cost
    assert len(pairs)-far <= n*(M//2)
    return len(pairs), far


if __name__ == "__main__":
    checked = 0
    for m in range(1,9):
        M = lcm(*range(1,m+1))
        for d in range(2*M):
            val = sum(prob*survival(q,d) for q,prob in widths(M,m))
            assert val >= kappa(m)
        checked += 2*M
    for q in range(1,36):
        for d in range(4*q):
            assert survival(q,d) == direct(q,d)
            assert survival(q,d) == abs(2*survival(2*q,d)-1)
    print("Exact row probabilities and the doubling identity through q=35;",
          checked,"weighted residues for scale families m=1..8.")
    totals = Counter()
    for mask in range(1<<10):
        A=tuple(i for i in range(10) if mask>>i&1)
        for M,m in ((2,2),(6,3)):
            w,f = check_set(A,M,m)
            totals["sets"] += 1
            totals["far"] += f
    print(totals["sets"], "set/scale cases including", totals["far"],
          "long rounded rows; all weighted mapping and minimum-deletion inequalities verified.")
    for m in (2,4,8):
        M = 100*lcm(*range(1,m+1))
        long_d = (3*M-2)//2
        rate = sum(w*survival(q,long_d) for q,w in widths(M,m))
        print("m",m,"floor",kappa(m),"long-row near-sharp rate",rate)
