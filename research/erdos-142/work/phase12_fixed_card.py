"""Exact combinatorial checks for the fixed-cardinality moment repair."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def legal(sites, p):
    return not any((2*y-x) % p in sites for x in sites for y in sites if x != y)


def check_inverse(p):
    triples = list(combinations(range(p), 3))
    quads = list(combinations(range(p), 4))
    # A deliberately asymmetric right-hand side checks the entire construction
    # without replacing the triple space by an affine quotient.
    residual = {t: (t[0]+2*t[1]**2-t[2]) if legal(t,p) else 0 for t in triples}
    f = {}
    for t, value in residual.items():
        for j in range(4):
            for subset in combinations(t,j):
                f[subset] = f.get(subset,0)+value
    a = [F(0)]*4
    a[3] = F(1,p-6)
    for j in (2,1,0):
        a[j] = -(3-j)*a[j+1]/(p-3-j)
    g = {t:sum(a[j]*sum(f[u] for u in combinations(t,j))/(4-j) for j in range(4))
         for t in triples}
    h = {q:sum(g[t] for t in combinations(q,3)) for q in quads}
    full = dict.fromkeys(triples,F(0))
    restricted = dict(full)
    for q, value in h.items():
        possible = legal(q,p)
        for t in combinations(q,3):
            full[t] += value
            if possible:
                restricted[t] += value
    assert full == residual
    gnorm = max(abs(v) for v in g.values())
    for t in triples:
        if legal(t,p):
            assert abs(residual[t]-restricted[t]) <= 36*gnorm

    pairs = list(combinations(range(p),2))
    b = dict.fromkeys(pairs,0)
    for i,j,k,l in combinations(range(p),4):
        # Alternating cycles preserve all row sums.
        v = (i+2*j+3*k+4*l) % 7-3
        for e,sign in [((i,j),1),((j,k),-1),((k,l),1),((i,l),-1)]:
            b[e] += sign*v
    assert all(sum(v for e,v in b.items() if i in e) == 0 for i in range(p))
    norm = sum(v*v for v in b.values())
    total = masked = F(0)
    for (i,j,k,l),val in h.items():
        term = 2*val*(b[i,j]*b[k,l]+b[i,k]*b[j,l]+b[i,l]*b[j,k])
        total += term
        if legal((i,j,k,l),p):
            masked += term
    harmonic = -4*sum(g[i,j,k]*(b[i,j]*b[i,k]+b[i,j]*b[j,k]+b[i,k]*b[j,k])
                      for i,j,k in triples)
    assert total == harmonic
    assert abs(total) <= 4*p*gnorm*norm
    assert abs(masked-total) <= 24*p*gnorm*norm
    print(p, len(triples), "row equations and harmonic cancellation verified")


def constants():
    pmin = 10**40
    rmax, rmin = F(1,10**12), F(1,2*10**12)
    assert 1 + F(1,pmin*rmin) < 2
    assert 11+509*257*rmax <= 12
    assert 1728*2 < pmin
    assert 28*96*12 == 32256
    # Upper bounds relative to u² for the low-order and quartic changes.
    loss = 2/(rmin*pmin) + F(24,10**20) + F(64,pmin) + 32256*rmax
    assert loss < F(1,100)
    assert F(1,4)-540*rmax-79872*rmax*rmax > F(1,5)
    assert F(4608,pmin) < rmin/2
    assert 257*((1+rmax)**4-1) < F(1,2)
    print("absolute constants verified by rational arithmetic")


if __name__ == "__main__":
    constants()
    for prime in (11,17,23):
        check_inverse(prime)
