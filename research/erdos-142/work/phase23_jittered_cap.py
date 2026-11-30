"""Exact finite example and certificates for the jittered macro-set construction.

No external dependencies. Differences are ordinary representatives: the chosen
prime is more than eight times the occupied diameter, so squared norms can be
summed on the support without materializing the entire cyclic group.
"""

from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from random import Random


def prime_above(n):
    p = n + 1 + n % 2
    while any(p % q == 0 for q in range(3, isqrt(p)+1, 2)):
        p += 2
    return p


def convolve(f, kernel):
    g = Counter()
    for i, weight in kernel:
        for t, v in f.items():
            g[t+i] += weight*v
    return g


def relative_square(f, p):
    # Intersections of f and its translate suffice for the Dirichlet energy.
    energy = sum(v*v for v in f.values())
    variation = 2*(energy-sum(v*f.get(t+1,0) for t,v in f.items()))
    return Q(p*variation, p*energy-sum(f.values())**2)


def run(rank, b):
    macro = [0]
    for i in range(rank):
        macro += [v+3**i for v in macro]
    m = max(macro)+1
    h = len(macro)
    stride = 4*b+4
    p = prime_above(9*stride*m)
    rng = Random(142)
    points = [stride*i+rng.randrange(b) for i in macro]
    a = {x+e for x in points for e in (0,1)}
    assert len(a) == 2*h
    assert all((2*y-x)%p not in a for x in a for y in a if x != y)
    diff = Counter(x-y for x in points for y in points)
    c = convolve(diff, [(-1,1),(0,2),(1,1)])
    assert min(c)>-p//4 and max(c)<p//4 and c[0]==2*h and c[1]==h
    assert sum(c.values()) == len(a)**2
    j = convolve(c,[(-2,1),(-1,2),(0,3),(1,2),(2,1)])
    raw, smooth = relative_square(c,p),relative_square(j,p)
    print(f"macro ternary digits={rank}, b={b}, M={m}, prime={p}, |A|={len(a)}, C(1)={c[1]}")
    print("all non-diagonal cyclic progressions excluded; centered relative squared errors:",
          f"raw={raw}, five-tap={smooth}")
    return raw, smooth


if __name__ == "__main__":
    run(7,5)
    raw, smooth = run(10,8)
    assert (raw, smooth) == (Q(984458049121,7480932208189),
                             Q(404487602196290,7545756925928523))
    # Exact bound in the existence argument, without constructing 2^100 jitters.
    k, b = 100, 1024
    e2 = Q(12*4**k*(2*b+1),16*(6**k-4**k))
    assert e2 < Q(1,4096**2)
    bound = 2*(Q(3,b)+Q(2,4096))/(1-Q(1,4096))
    assert bound == Q(4,585)
    print("100-digit analytical existence certificate: raw centered L2 ratio < 4/585")
