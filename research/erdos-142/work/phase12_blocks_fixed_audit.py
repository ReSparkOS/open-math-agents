"""Exact fixed-cardinality four-site and full degree-two Gram audit on F_p.

Run e.g. python work/phase12_blocks_fixed_audit.py 61 5.
Only standard-library arithmetic. A failing optional four-site law is reported
separately from the moment identities and the PSD condition.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import isqrt, lcm, prod


def linear_solve(a, y):
    rows = [[Q(x) for x in row] + [rhs] for row, rhs in zip(a, y)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                rows[j] = [v - row[i] * w for v, w in zip(row, rows[i])]
    return [row[-1] for row in rows]


def psd_rank(a):
    """Exact symmetric elimination, including null rows."""
    a = [row.copy() for row in a]
    previous = 1
    rank = 0
    for i in range(len(a)):
        pivot = a[i][i]
        if pivot == 0 and all(x == 0 for x in a[i][i:]):
            continue
        if pivot <= 0:
            return None
        rank += 1
        for j in range(i + 1, len(a)):
            for k in range(j, len(a)):
                entry, rem = divmod(pivot * a[j][k] - a[j][i] * a[i][k], previous)
                assert rem == 0
                a[j][k] = a[k][j] = entry
        previous = pivot
    return rank


def audit(p, k):
    assert p >= 11 and all(p % i for i in range(2, isqrt(p) + 1))
    assert 3 <= k <= p
    rho = Q(k, p)
    y2 = Q(k * (k - 1), p * (p - 1))
    y3 = y2 * (k - 2) / (p - 5)
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    @cache
    def canon(s):
        if len(s) < 2:
            return (0,) if s else ()
        return min(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in s))
                   for a in s for b in s if a != b)

    def reps(n):
        return sorted({canon((0, 1) + xs) for xs in combinations(range(2, p), n-2)})

    @cache
    def legal(s):
        return all((x+y)*inv[2] % p not in s for x,y in combinations(s,2))

    weights = {-2:-1, -1:2, 0:2, 1:2, 2:-1}
    frequencies = [(h, prod(weights[v] for v in h))
                   for h in product(weights, repeat=4) if sum(h) % p == 0]
    @cache
    def raw4(s):
        return (rho**4 / 16) * sum(w for h,w in frequencies
                                  if sum(x*t for x,t in zip(h,s)) % p == 0)

    triples = [t for t in reps(3) if legal(t)]
    idx = {t:i for i,t in enumerate(triples)}
    quartets = reps(4)
    a = []
    rhs = []
    for t in triples:
        row = [0]*len(triples)
        remainder = (k - 3)*y3
        for x in range(p):
            if x in t: continue
            u = canon(tuple(sorted(t + (x,))))
            if not legal(u): continue
            remainder -= raw4(u)
            for v in combinations(u, 3):
                row[idx[canon(v)]] += 1
        a.append(row)
        rhs.append(remainder)
    g = linear_solve(a, rhs)
    moments = {():Q(1), (0,):rho, (0,1):y2}
    for t in reps(3):
        moments[t] = y3 if legal(t) else Q(0)
    for u in quartets:
        moments[u] = (raw4(u) + sum(g[idx[canon(v)]] for v in combinations(u,3))
                      if legal(u) else Q(0))
    for t, y in moments.items():
        if len(t) <= 3:
            assert sum(moments[canon(tuple(sorted(t+(x,))))] for x in range(p) if x not in t) == (k - len(t))*y

    denom = lcm(*(x.denominator for x in moments.values()))
    iy = {t:int(denom*y) for t,y in moments.items()}
    ranks = []
    mon = [s for n in range(3) for s in combinations(range(p),n)]
    for mode in ("T", "H"):
        orbits = {}
        for s in mon:
            if mode == "T":
                key = (tuple(sorted((x - min(s)) % p for x in s)) if s else ())
                if len(key) == 2:
                    key = (0,min(key[1],p-key[1]))
            else:
                key = min(tuple(sorted(x*a % p for x in s)) for a in range(1,p))
            orbits.setdefault(key,[]).append(s)
        orbits = list(orbits.values())
        matrix = [[len(u)*sum(iy[canon(tuple(sorted(set(u[0]+s))))] for s in v)
                   for v in orbits] for u in orbits]
        assert matrix == list(map(list,zip(*matrix)))
        ranks.append((len(orbits),psd_rank(matrix)))
    smallest = min(sum((-1)**len(v)*iy[canon(tuple(sorted(t+v)))]
                       for j in range(5-len(t)) for v in combinations(set(u)-set(t),j))
                   for u in quartets for i in range(5) for t in combinations(u,i))
    print(f"p={p} k={k} inclusion=exact Gram (dimension,PSD rank)={ranks}"
          f" all_four_site_laws={smallest >= 0} min_quartet_nonnegative="
          f"{min(moments[s] for s in quartets if legal(s)) >= 0}",flush=True)
    return ranks, smallest >= 0


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    audit(args.p,args.k)
