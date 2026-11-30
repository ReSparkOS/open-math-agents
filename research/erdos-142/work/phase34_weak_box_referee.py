"""Exact continuum weak-midpoint verification for open planar rational boxes.

Run with no arguments for the fixtures, or supply a JSON list of records
{"box":[[xlo,xhi],[ylo,yhi]], "center":[a,b], "offset":c}.
Fractions may be strings such as "1/6", or JSON integers. The boxes must
be disjoint and contained in [0,1]^2. The height is ||p-center||^2+offset.
Exit status for a user-supplied file is 0 for valid or 1 for a violation.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys


def blend(x,y,t):
    return tuple(u+t*(v-u) for u,v in zip(x,y))


def clip(poly,side,bound):
    """Intersect a cyclic polygon with side*(p+q-bound)>=0."""
    cut=[]
    for x,y in zip(poly,poly[1:]+poly[:1]):
        h=side*(sum(x)-bound)
        k=side*(sum(y)-bound)
        if h>=0:
            cut.append(x)
        if h*k<0:
            cut.append(blend(x,y,h/(h-k)))
    return list(dict.fromkeys(cut))


@dataclass(frozen=True)
class Chart:
    box: tuple
    center: tuple
    offset: F=F(0)

    def contains(self,p):
        return all(lo<x<hi for x,(lo,hi) in zip(p,self.box))

    def value(self,p):
        return sum((x-a)**2 for x,a in zip(p,self.center))+self.offset


@dataclass(frozen=True)
class Minimum:
    value: F
    point: tuple
    interior: tuple


@lru_cache(maxsize=8192)
def axis(P,Q,M,a,b,c,e):
    """Return exact infimum of one axis on its open feasible rows."""
    p,Phi=P
    q,Qhi=Q
    poly=[(p,q),(Phi,q),(Phi,Qhi),(p,Qhi)]
    poly=clip(poly,1,2*M[0]+e)
    poly=clip(poly,-1,2*M[1]+e)
    if len(poly)<3:
        return None
    edges=list(zip(poly,poly[1:]+poly[:1]))
    if sum(x[0]*y[1]-x[1]*y[0] for x,y in edges)==0:
        return None
    inside=tuple(sum(v[i] for v in poly)/len(poly) for i in range(2))
    if inside[0]==inside[1]:
        inside=blend(inside,next(v for v in poly if v[0]!=v[1]),F(1,2))
    def gap(x):
        u,v=x
        return (u-a)**2+(v-b)**2-2*((u+v-e)/2-c)**2
    candidates=list(poly)
    for x,y in edges:
        # On this edge the quadratic coefficient is half the squared
        # difference of the two endpoint velocities.
        du,dv=y[0]-x[0],y[1]-x[1]
        quadratic=(du-dv)**2/2
        if quadratic:
            linear=gap(y)-gap(x)-quadratic
            t=-linear/(2*quadratic)
            if 0<t<1:
                candidates.append(blend(x,y,t))
    # The Hessian has kernel (1,1). At an interior stationary minimum the
    # whole line in that direction has the same value and meets the boundary.
    location=min(candidates,key=lambda v:(gap(v),v))
    return Minimum(gap(location),location,inside)


def check_specs(charts):
    if not charts:
        raise ValueError("empty list of charts")
    for c in charts:
        if len(c.box)!=2 or len(c.center)!=2 or any(
                not 0<=lo<hi<=1 for lo,hi in c.box):
            raise ValueError("boxes must be nonempty planar unit-square boxes")
    for a,b in combinations(charts,2):
        if all(max(lo,lo2)<min(hi,hi2) for (lo,hi),(lo2,hi2) in zip(a.box,b.box)):
            raise ValueError("the interiors of distinct chart boxes overlap")


def check(charts):
    check_specs(charts)
    counts={"total":0,"open":0,"positive":0,"zero":0,"negative":0}
    best=None
    for i,k in combinations_with_replacement(range(len(charts)),2):
        A,C=charts[i],charts[k]
        for j,B in enumerate(charts):
            for carry in product((-1,0,1),repeat=2):
                counts["total"]+=1
                parts=[axis(A.box[t],C.box[t],B.box[t],
                            A.center[t],C.center[t],B.center[t],carry[t]) for t in range(2)]
                if None in parts:
                    continue
                counts["open"]+=1
                gap=sum(s.value for s in parts)+A.offset+C.offset-2*B.offset
                counts["negative" if gap<0 else "positive" if gap>0 else "zero"]+=1
                if best is None or gap<best[0]:
                    best=(gap,(i,j,k),carry,parts)
    assert best is not None
    return counts,best


def negative_witness(charts,best):
    minimum,(i,j,k),e,parts=best
    assert minimum<0
    t=F(1,2)
    while True:
        horizontal,vertical=(blend(a.point,a.interior,t) for a in parts)
        p=(horizontal[0],vertical[0])
        q=(horizontal[1],vertical[1])
        m=tuple((x+y-v)/2 for x,y,v in zip(p,q,e))
        assert charts[i].contains(p) and charts[j].contains(m) and charts[k].contains(q)
        val=charts[i].value(p)+charts[k].value(q)-2*charts[j].value(m)
        if p!=q and val<0:
            return p,m,q,val
        t/=2


def printable(p):
    return "("+", ".join(map(str,p))+")"


def report(name,charts):
    counts,best=check(charts)
    area=sum((b-a)*(d-c) for ((a,b),(c,d)) in (p.box for p in charts))
    print(name, "area",area,"branches",counts,"infimum",best[0])
    if best[0]<0:
        p,m,q,v=negative_witness(charts,best)
        print("  proper interior witness:",printable(p),printable(m),printable(q),
              "carry",best[2],"gap",v)
    return best[0]


def pullback(width):
    return [Chart(((F(i,3),F(i,3)+width/3),(F(0),F(1,2))),(F(i,3),F(0)))
            for i in range(3)]


def fivefold():
    """Different boxes about a five-point fibre of (x+2y,-2x+y) mod 1."""
    base=(F(2,75),F(23,150))
    cells=[]
    for j in range(5):
        x,y=(base[0]+F(j,5))%1,(base[1]+F(2*j,5))%1
        z,t=x+2*y,-2*x+y
        u,v=z//1,t//1
        assert (z-u,t-v)==(F(1,3),F(1,10))
        rx,ry=(F(1,60),F(1,120)) if j%2==0 else (F(1,120),F(1,50))
        cells.append(Chart(((x-rx,x+rx),(y-ry,y+ry)),
                           (F(u-2*v,5),F(2*u+v,5)),F(2,7)))
    return cells


def parse_chart(row):
    def rational(x):
        if type(x) not in (str,int):
            raise ValueError("use rational strings or integers")
        return F(x)
    return Chart(tuple(tuple(map(rational,r)) for r in row["box"]),
                 tuple(map(rational,row["center"])),rational(row.get("offset",0)))


if __name__=="__main__":
    if len(sys.argv)>1:
        charts=[parse_chart(row) for row in json.loads(Path(sys.argv[1]).read_text())]
        raise SystemExit(int(report("input",charts)<0))
    full=pullback(F(1,2))
    assert report("threefold pullback of the half square",full)==0
    orbit=[(F(1,12)+F(i,3),F(1,4)) for i in range(3)]
    for j in range(3):
        p,m,q=orbit[(j-1)%3],orbit[j],orbit[(j+1)%3]
        assert full[j].contains(m)
        assert all((x+y-2*z).denominator==1 for x,y,z in zip(p,q,m))
    print("  three-cycle:",*[printable(p) for p in orbit],
          "; summing the three strict gains is impossible")
    w=F(3,5)
    rectangle=[Chart(((F(0),w),(F(0),F(1,2))),(w/2,F(1,4)))]
    assert report("3/5-by-1/2, optimally centered",rectangle)==-F(1,10)
    assert report("threefold pullback of the enlarged rectangle",pullback(w))==-F(7,90)
    skew=fivefold()
    assert report("asymmetric boxes over a rotated five-point fibre",skew)==0
    damaged=[Chart(skew[0].box,skew[0].center,skew[0].offset-F(1,100))]+skew[1:]
    assert report("same five boxes with one height shifted",damaged)<0
    # An edge-interior minimizer is genuinely needed for this one-axis branch.
    sample=axis((F(0),F(1)),(F(0),F(1)),(F(0),F(1)),F(1,4),-F(1,2),F(0),0)
    assert sample.value==F(3,16) and sample.point==(F(1,2),F(0))
    print("Edge-interior minimum:", sample.value, "at", tuple(map(str,sample.point)))
