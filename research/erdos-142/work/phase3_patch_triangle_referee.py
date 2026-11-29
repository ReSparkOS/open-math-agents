"""Verify a triangle-patch certificate with exact fractions and integer grids.

Each phase is represented by the signs of six lines in the unit square. Find
all sign regions by vertical dissection; then check every stored support in
each region using actual mod-48 point reflections. Standard library only.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys


# Boundaries from the inequalities of T and from axes/diagonal of the window.
# Format (a,b,c) means a*u+b*v=c for u,v in (0,1).
LINES=((1,1,F(1)),(1,1,F(1,5)),(1,1,F(6,5)),
       (2,1,F(1,5)),(2,1,F(6,5)),(2,1,F(11,5)))


def signature(u,v):
    diffs=[a*u+b*v-c for a,b,c in LINES]
    assert all(diffs)
    return tuple(t>0 for t in diffs)


def dissect():
    # Include top and bottom when collecting all critical abscissae.
    lines=LINES+((0,1,F(0)),(0,1,F(1)))
    breaks={F(0),F(1)}
    for (a,b,c),(d,e,f) in combinations(lines,2):
        det=a*e-d*b
        if det:
            u=(c*e-f*b)/det; v=(a*f-d*c)/det
            if 0<u<1 and 0<=v<=1: breaks.add(u)
    xs=sorted(breaks)
    out={}
    for x,x1 in zip(xs,xs[1:]):
        u=(x+x1)/2
        verticals=sorted({(c-a*u)/b for a,b,c in lines if 0<=(c-a*u)/b<=1})
        for lo,hi in zip(verticals,verticals[1:]):
            v=(lo+hi)/2
            key=signature(u,v)
            weight=(x1-x)*(hi-lo) # exact area: affine gap evaluated at x midpoint
            if key in out:out[key][0]+=weight
            else:out[key]=[weight,(u,v)]
    assert sum(rec[0] for rec in out.values())==1
    return out


def inside(a,b):
    cut=F(1,240)
    h,l=a>=F(1,2),b>=F(1,2)
    s=a+b
    if h and F(2,3)<s<F(7,6):return True
    if not F(7,6)+cut<s<F(17,12):return False
    if h and not l:return True
    return not h and l and a+s>F(3,2)+cut


def verify(path):
    data=json.loads(path.read_bytes())
    assert (data["q"],F(data["epsilon"]),F(data["threshold"]))==(48,F(1,240),F(1,8))
    phases=dissect()
    total=0
    for d in data["phases"]:
        key=signature(*map(F,d["representative"]))
        area,(u,v)=phases.pop(key)
        assert area==F(d["area"])
        exterior=set()
        for i,j in product(range(48),repeat=2):
            if (i%24)+(j%24)+u+v>=6 and inside((i+u)/48,(j+v)/48):
                exterior.add((i,j))
        query={(i,j,t) for i,j in product(range(24),repeat=2) for t in (1,2) if i+j+u+v<6}
        for i,j,t,mask in d["obstructions"]:
            query.remove((i,j,t))
            target=(i+24*(t//2),j+24*(t%2))
            code=int(mask,16)
            assert code>0 and code.bit_length()<=48**2
            points={divmod(k,48) for k in range(code.bit_length()) if code>>k&1}
            assert target in points and points-{target}<=exterior
            # Every occupied class must supply a strict row with both endpoints
            # in this same core; a highest class cannot satisfy its own row.
            for a,b in {(x%24,y%24) for x,y in points}:
                assert any((x,y)!=(z:=((2*a-x)%48,(2*b-y)%48)) and z in points
                           for x,y in points)
            total+=1
        assert not query
    assert not phases
    print("PASS.",len(data["phases"]),"open phase chambers;",total,"mixed-tag cores.")
    print("Quotient triangle area",F(1,8)**2/2,"lifted change domain",4*F(1,8)**2/2)


if __name__=="__main__":verify(Path(sys.argv[1]))
