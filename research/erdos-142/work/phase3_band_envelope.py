"""Exact diagonal-slice upper bound for a two-threshold planar family.

Partition the triangle 0 <= t <= u <= 2 by every change of integration knots.
The integral is quadratic on each piece. On a triangulation the values at the
vertices and edge midpoints determine it; check its extrema by differentiation.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
from torus_polygons import area, restrict


KNOTS = tuple(map(Q, ("0","1/2","3/4","1","5/4","3/2","2")))
PARAMETER_TRIANGLE = [(Q(0),Q(0)),(Q(2),Q(2)),(Q(0),Q(2))]
TARGET = Q(7,24)


def midpoint(a,b):
    return tuple((v+w)/2 for v,w in zip(a,b))


def length(s,mixed,high):
    ell=max(Q(0),min(s-Q(1,2),Q(3,2)-s))
    k=max(Q(0),min(s-1,2-s))
    return min(Q(1,2),mixed*ell+high*k)


@lru_cache(None)
def envelope(p):
    t,u=p
    c=t+Q(1,2)
    v=(1+t+u)/2
    knots=sorted(set(KNOTS+(t,u,c,v)))
    total=Q(0)
    for a,b in zip(knots,knots[1:]):
        s=(a+b)/2
        if not t<s<v:
            continue
        mixed=1+int(s>u)
        high=int(s<c)
        total+=(b-a)*(length(a,mixed,high)+length(b,mixed,high))/2
    return total


def arrangement():
    expressions=[(0,0,k) for k in KNOTS]
    expressions += [(1,0,0),(0,1,0),(1,0,Q(1,2)),(Q(1,2),Q(1,2),Q(1,2))]
    # Split at the candidate optimum as well. This makes a Bernstein
    # nonnegativity certificate available to an independent checker.
    lines={(Q(1),Q(0),-Q(2,3)),(Q(0),Q(1),-Q(7,6))}
    for left,right in combinations(expressions,2):
        a,b,c=(Q(x-y) for x,y in zip(left,right))
        if a or b:
            scale=a or b
            lines.add((a/scale,b/scale,c/scale))
    pieces=[PARAMETER_TRIANGLE]
    for a,b,c in sorted(lines):
        new=[]
        for poly in pieces:
            values=[a*x+b*y+c for x,y in poly]
            if min(values)<0<max(values):
                for sign in (-1,1):
                    cut=restrict(poly,lambda p: sign*(a*p[0]+b*p[1]+c))
                    assert cut and area(cut)>0
                    new.append(cut)
            else:
                new.append(poly)
        pieces=new
    assert sum(map(area,pieces))==2
    return pieces


def maximum(tri):
    A,B,C=tri
    c,fb,fc=map(envelope,tri)
    ab,bc,ac=[envelope(midpoint(i,j)) for i,j in ((A,B),(B,C),(A,C))]
    xx=2*(fb+c-2*ab)
    yy=2*(fc+c-2*ac)
    x=fb-c-xx
    y=fc-c-yy
    xy=4*(bc-c)-(xx+yy)-2*(x+y)
    coeff=(c,x,y,xx,xy,yy)
    def ev(r,s):
        return c+x*r+y*s+xx*r*r+xy*r*s+yy*s*s
    unit=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))]
    candidates=list(unit)
    for a,b in combinations(unit,2):
        v0=ev(*a); v1=ev(*b); vm=ev(*midpoint(a,b))
        quad=2*(v0+v1-2*vm)
        if quad<0:
            r=(v0+quad-v1)/(2*quad)
            if 0<r<1: candidates.append(tuple(i+(j-i)*r for i,j in zip(a,b)))
    det=4*xx*yy-xy*xy
    if det:
        r=(xy*y-2*yy*x)/det; s=(xy*x-2*xx*y)/det
        if 0<r and 0<s and r+s<1: candidates.append((r,s))
    # If the Hessian is singular an interior maximum also occurs on the boundary.
    value=max(ev(*p) for p in candidates)
    winners=[tuple(a+(b-a)*r+(c-a)*s for a,b,c in zip(A,B,C))
             for r,s in candidates if ev(r,s)==value]
    return value,winners,coeff


if __name__=="__main__":
    pieces=arrangement()
    items=[]
    for poly in pieces:
        for j in range(1,len(poly)-1):
            tri=(poly[0],poly[j],poly[j+1])
            val,where,coeff=maximum(tri)
            items.append(dict(triangle=tri,upper=val,at=where,coeff=coeff))
    best=max(e["upper"] for e in items)
    locations={p for e in items if e["upper"]==best for p in e["at"]}
    print("Regions",len(pieces),"triangles",len(items),"maximum",best,"sample maximizers",locations)
    assert best==TARGET and locations=={(Q(2,3),Q(7,6))}
    Path(sys.argv[1]).write_text(json.dumps(items,default=str,separators=(",",":"))+"\n",encoding="utf8")
