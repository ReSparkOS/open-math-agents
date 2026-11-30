"""Exact fixed-midpoint matching for lower/upper old deletions.

All polygons and transformations use fractions. The shoelace area at the limit is
checked against the separate active-slope integral. Bounds at finite q only use
occupied new middles, even with positive trim.
"""
from fractions import Fraction as F
from pathlib import Path
from phase25_active_corner import cost
from phase25_corner_trade import original, p

def clip(vertices, alpha, beta, gamma):
    # Keep alpha*t+beta*x<=gamma.
    result = []
    if not vertices:
        return result
    for start, end in zip(vertices, vertices[1:]+vertices[:1]):
        u = gamma-alpha*start[0]-beta*start[1]
        v = gamma-alpha*end[0]-beta*end[1]
        if u >= 0:
            result.append(start)
        if (u < 0 < v) or (v < 0 < u):
            s = u/(u-v)
            result.append(tuple(a+s*(b-a) for a,b in zip(start,end)))
    return result

def area(vertices):
    return abs(sum(t*b-x*a for (t,x),(a,b) in zip(vertices,vertices[1:]+vertices[:1])))/2

def envelope(n):
    return min(b+s*(n-p.h) for b,s in original)

def obstruction(displacement, eps, eta):
    # Center is specified by its physical doubled base, and only one high lift is needed.
    n = p.H-eta
    a = envelope(n)-displacement+eta
    assert p.h+eps < n and 0 < a < min(F(1,2),p.L-n)
    assert eta == 0 or a > envelope(n)-displacement
    w = 1-a, 1-p.L+n+a
    T = n-p.h-eps
    J = [(F(0),F(0)),(T,F(0)),(T,F(1,2)),(F(0),F(1,2))]
    J = clip(J,-1,1,p.A-F(1,2))   # p2 >= 0
    for b,s in original:
        J = clip(J,s,1,b+s*(n-p.h)-eps-a)
    upper = []
    for t,x in J:
        px,py = F(1,2)+x, p.A+t-F(1,2)-x
        zx,zy = w[0]-px, w[1]-py
        su = zx+zy
        tau = p.profile.displacement(su)
        assert 0<=px<=1 and 0<=py<=1 and p.A<=px+py<=p.B and px>=F(1,2)
        assert 0<=zx<=F(1,2) and F(1,2)<=zy<=1 and p.B+eps<=su<=p.c
        assert zx>=F(3,2)+eps-tau-su
        upper.append((zx,zy))
    assert area(J)==area(upper)
    return area(J)

if __name__ == '__main__':
    g = min(s for _,s in original)
    for width in (F(1,64),F(33,1024)):
        for eps in (F(0),F(1,10**9)):
            d = g*width
            target = obstruction(d,eps,F(0))
            assert target == cost(d,eps)[0]
            print("v",width,"eps",eps,"limiting matched area",target)
            previous = F(0)
            for power in (8,12,16,20,24,32):
                matched = obstruction(d,eps,F(1,2**power))
                assert previous<=matched<target
                previous=matched
            assert target-previous<F(1,10**10)
            print("finite gap at eta=2^-32 <",F(1,10**10))

