"""Exact area integration of a complete four-selector and local sign tests.

Run: python work/phase20_four_arc_selector.py
Uses only the Python standard library.
"""
from fractions import Fraction as Q
from itertools import product


def arcs(b):
    return [(-2,-1-b),(-1,b-1),(1-b,1),(1+b,2)]


def ratio(b):
    """Work on a circle of circumference eight with the arcs in [-2,2]."""
    total=Q(0)
    for (i,j),(k,l),(p,q) in product(arcs(b),repeat=3):
        def below(v):
            def square(s):
                return max(Q(0),s)**2
            return (square(v-i-k)-square(v-j-k)-square(v-i-l)+square(v-j-l))/2
        total+=below(2*q)-below(2*p)
    return total/2


def triangle_pairing(left,right):
    """Integral against sign(1-u-v) on [0,1]^2 using equal subcells."""
    d=len(left)
    assert d==len(right)
    return Q(sum(left[i]*right[j]*((i+j<d-1)-(i+j>d-1))
                 for i,j in product(range(d),repeat=2)),d*d)


def verify():
    # Breakpoints occur precisely among roots of affine truncated-square arguments.
    end0=[v for pair in arcs(0) for v in pair]
    end1=[v for pair in arcs(1) for v in pair]
    ends=list(zip(end0,end1))
    breaks={Q(0),Q(1)}
    for p,u,v in product(ends,repeat=3):
        g0=2*p[0]-u[0]-v[0]
        g1=2*p[1]-u[1]-v[1]
        if g0!=g1 and 0<Q(g0,g0-g1)<1:
            breaks.add(Q(g0,g0-g1))
    cuts=sorted(breaks)
    assert cuts==[0,Q(1,3),Q(1,2),Q(2,3),1]
    polys=[(-3,0,1),(15,-12,3),(-9,12,-3),(9,-12,5)]
    minima=[]
    for l,r,(a,b,c) in zip(cuts,cuts[1:],polys):
        assert all(ratio(x)==a*x*x+b*x+c for x in (l,(l+r)/2,r))
        points=[l,r]
        if a>0 and l<-Q(b,2*a)<r:
            points.append(-Q(b,2*a))
        minima.append(min((ratio(x),x) for x in points))
    assert min(minima)==(Q(3,5),Q(2,5))
    print("arc-family minimum = 3/5 at b=2/5; four quadratic pieces checked")
    # Recover the 40-cell shape independently from the arcs and a circle translation.
    mask=set()
    for j in range(40):
        x=((Q(2*j+1,10)-1+4)%8)-4
        if any(a<x<b for a,b in arcs(Q(2,5))):
            mask.add(j)
    assert mask=={0,1,8,9,12,13,14,35,36,37}
    assert {i%10 for i in mask}==set(range(10))
    print("full 40-cell four-selector:",sorted(mask))
    neutral=[1,1,-1,1,-1,-1]
    left=[-1,-1,1,1]
    right=[-1,1,1,-1]
    assert sum(neutral)==sum(left)==sum(right)==0
    assert triangle_pairing(neutral,neutral)==0
    assert triangle_pairing(left,right)==-Q(1,4)
    print("local neutral and strict pairings = 0 and -1/4")


if __name__=="__main__":
    verify()
