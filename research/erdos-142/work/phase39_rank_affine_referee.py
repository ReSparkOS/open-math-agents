"""Independent exact checks for affine restriction and the weight-sliced digit bound."""

from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb


def standard_variance():
    n, p = 3, 59
    N = 3**n
    C = {0, 2, 3, 7, 8, 10, 15, 19, 21, 24, 26}
    assert all(x == y or (2*y-x) % p not in C for x in C for y in C)
    modes = list(product(range(3), repeat=n))
    digits = [tuple(x//3**i % 3 for i in range(n)) for x in range(N)]
    phases = [[sum(u*v for u,v in zip(w,x)) % 3 for x in digits] for w in modes]
    totals = [0 for _ in modes]
    rows = 0
    for a in range(1,p):
        for b in range(p):
            A = {(a*x+b)%p for x in C if (a*x+b)%p < N}
            for i, phase in enumerate(phases):
                h = [0,0,0]
                for x in A:
                    h[phase[x]] += 1
                # Multiplying the unnormalized centered mode by p clears q=|C|/p.
                u,v = p*(h[0]-h[2]),p*(h[1]-h[2])
                if i == 0:
                    u -= N*len(C)
                totals[i] += u*u-u*v+v*v
            rows += 1
    q = F(len(C),p)
    var = q*(1-q)*p/(N*(p-1))
    for i,s in enumerate(totals):
        assert F(s, rows*(p*N)**2) == (var if i else var*(p-N)/p)
    print("Exact orbit variance for", rows, "affine maps and", len(modes),
          "modes; nonzero", var, "constant", var*(p-N)/p)


def weight_sharpness():
    # n=4,k=1 makes the nonzero-mode amplitude sqrt(4)=2.
    n=4
    points=list(product(range(3), repeat=n))
    diag=Counter()
    for j in range(n):
        for t in range(3):
            # Real function with mean zero and two conjugate coefficients, both magnitude 2.
            vals=[4 if x[j]==t else -2 for x in points]
            cylinder=[v for x,v in zip(points,vals) if x[j]==t]
            assert F(sum(cylinder),len(cylinder)) == 4
            for i in range(n):
                for c in (1,2):
                    bins=[sum(v for x,v in zip(points,vals) if c*x[i]%3==r) for r in range(3)]
                    u,v=bins[0]-bins[2],bins[1]-bins[2]
                    diag[i,c]+=F(u*u-u*v+v*v,len(points)**2)
    assert all(s==12 for s in diag.values()) and len(diag)==8
    assert 4**2 == 4*comb(n,1)*comb(1,1)
    print("Covariance sharpness: variance 1 on each of 8 nonconstant weight-one modes;",
          "a coordinate cylinder has discrepancy 4 at every draw.")


if __name__=="__main__":
    assert 11**19 * 7**60 < 15**60
    print("Exact bound: 11^19 * 7^60 < 15^60, for k <= 19n/60.")
    standard_variance()
    weight_sharpness()
