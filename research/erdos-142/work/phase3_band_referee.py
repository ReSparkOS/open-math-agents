"""Check the two-threshold slice bound independently with rational Bernstein coefficients.

Read only the triangles from the certificate. Recompute their integrated section
lengths directly from intersections with the four half-squares. No maximization
or stationary-point test is used.
"""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import sys

H=F(1,2)
TARGET=F(7,24)
OPT=(F(2,3),F(7,6))


def cross(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def knots(t,u):
    return [F(0),H,F(3,4),F(1),F(5,4),F(3,2),F(2),t,u,t+H,(t+u+1)/2]


def upper(p):
    t,u=p
    def at(s):
        if not t<s<(t+u+1)/2: return F(0)
        def quadrant(i,j):
            # For x+y=s, the allowed x interval is the intersection below.
            return max(0,min((i+1)*H,s-j*H)-max(i*H,s-(j+1)*H))
        choices=quadrant(1,0)
        if s>u: choices+=quadrant(0,1)
        if s<t+H: choices+=quadrant(1,1)
        return min(H,choices)
    levels=sorted(set(knots(t,u)))
    return sum((b-a)*(at((2*a+b)/3)+at((a+2*b)/3))/2 for a,b in zip(levels,levels[1:]))


def edges(T):
    return zip(T,T[1:]+T[:1])


def main(path):
    tris=[tuple(tuple(map(F,p)) for p in row["triangle"]) for row in json.loads(path.read_text())]
    total=F(0); count=0; equal=set()
    for T in tris:
        assert cross(*T)>0 and all(0<=t<=u<=2 for t,u in T)
        total+=cross(*T)/2
        cuts=[knots(*p) for p in T]
        for i,j in combinations(range(len(cuts[0])),2):
            vals=[v[i]-v[j] for v in cuts]
            assert min(vals)>=0 or max(vals)<=0
        # Thus knot order is fixed and each integrated section is a quadratic.
        diag=[TARGET-upper(p) for p in T]
        assert min(diag)>=0
        equal.update(p for d,p in zip(diag,T) if d==0)
        for i,j in combinations(range(3),2):
            mid=tuple((a+b)/2 for a,b in zip(T[i],T[j]))
            off=(4*(TARGET-upper(mid))-diag[i]-diag[j])/2
            assert off>=0
        count+=6
    for A,B in combinations(tris,2):
        assert any(max(cross(a,b,p) for p in other)<=0 for own,other in ((A,B),(B,A))
                   for a,b in edges(own))
    assert total==2 and equal=={OPT} and upper(OPT)==TARGET
    print("PASS.",len(tris),"triangles cover the full parameter domain;",count,
          "nonnegative rational Bernstein coefficients. Equality only at",OPT)


if __name__=="__main__":
    main(Path(sys.argv[1]))
