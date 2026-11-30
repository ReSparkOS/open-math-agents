"""Read the actual Lean-bound physical strips and certify them independently.

Requires z3-solver. No generator, emitted tangent certificates or horizontal
bin estimates are imported. Run from any directory.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
try:
    import z3
except ImportError:
    sys.path.insert(0, str(ROOT / "work/board-0086-review/lib"))
    import z3


def read_strips():
    lean = (ROOT/"outputs/VariableCutArea.lean").read_text(encoding="utf-8")
    body = lean.split("private def strips : List Strip := [", 1)[1].split("]",1)[0]
    atom = r"\((-?\d+(?:/\d+)?)\)"
    rows = []
    for line in body.strip().splitlines():
        match = re.fullmatch("Strip.mk "+ " ".join([atom]*6), line.strip().rstrip(","))
        assert match, line
        rows.append(tuple(map(Q,match.groups())))
    assert len(rows) == 52
    assert re.search(r"def trim : ℝ := 1/100000000\b", lean)
    assert "def finiteTile (p : Pt) : Prop := tile trim trim (scorePatch trim trim) p" in lean
    assert "def witness : Set Pt := covered false strips" in lean
    return rows


def vertices(strip):
    l,r,m,b,k,c = strip
    assert l<r and m*l+b<=k*l+c and m*r+b<=k*r+c
    return ((l,m*l+b),(r,m*r+b),(r,k*r+c),(l,k*l+c))


def edges(vertices):
    return zip(vertices, vertices[1:]+vertices[:1])


def dx(a,b):
    return a[0]-b[0],a[1]-b[1]


def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]


def horizontal_area(polys):
    # Slice the physical UNION by y. Vertices and boundary crossings capture
    # every level where the order or number of horizontal endpoints can change.
    heights = {v[1] for poly in polys for v in poly}
    pieces = [edge for poly in polys for edge in edges(poly) if edge[0]!=edge[1]]
    for (a,b),(p,q) in combinations(pieces,2):
        if (max(a[0],b[0])<min(p[0],q[0]) or max(p[0],q[0])<min(a[0],b[0])
            or max(a[1],b[1])<min(p[1],q[1]) or max(p[1],q[1])<min(a[1],b[1])):
            continue
        u,v=dx(b,a),dx(q,p)
        den=cross(u,v)
        if den:
            t,s=cross(dx(p,a),v)/den,cross(dx(p,a),u)/den
            if 0<t<1 and 0<s<1:
                heights.add(a[1]+t*u[1])
    levels=sorted(heights)
    area=Q(0)
    for bottom,top in zip(levels,levels[1:]):
        y=(bottom+top)/2
        intervals=[]
        for poly in polys:
            points=[x0+(x1-x0)*(y-y0)/(y1-y0) for (x0,y0),(x1,y1) in edges(poly)
                    if min(y0,y1)<y<max(y0,y1)]
            if points:
                assert len(points)==2 and points[0]!=points[1]
                intervals.append((min(points),max(points)))
        intervals.sort()
        assert all(end<=start for (_,end),(start,_) in zip(intervals,intervals[1:])), (
            "positive overlap at height", y)
        area+=(top-bottom)*sum((r-l for l,r in intervals),Q(0))
    return area,len(levels)-1


def zq(x):
    return z3.RealVal(str(x))


def component_predicates(x,y):
    e=zq(Q(1,10**8))
    half=zq(Q(1,2))
    L,h,T,D,H,K=map(zq,(Q(49,80),Q(173,560),Q(11,112),Q(107,560),Q(453,1120),Q(239,2240)))
    A,B,c=map(zq,(Q(67,112),Q(123,112),Q(191,160)))
    sq=lambda x,y:z3.And(x>0,x<1,y>0,y<1)
    s=x+y
    old=z3.And(sq(x,y),s<c,z3.Or(z3.And(x>half,A<s,s<B),
             z3.And(x>half,y<half,s>B+e),
             z3.And(x<half,y>half,s>B+e,s+x>3*half+e)))
    out={"old":old}
    for i,j in ((1,0),(0,1),(0,0)):
        w,v=2*x-i,2*y-j
        a,n=1-w,w+v-zq(Q(111,80))
        z=D+2*n
        guard=z3.Or(n>K,n*L<(L-a)*z,z3.And(h<z,n*(L-(T+z-h))<(L-a)*z))
        keep=z3.And(sq(w,v),e<n,n<H,a<half,z3.Or(n<h,n<h+a-T),guard)
        if (i,j)==(0,0):
            root=n*(L+e-a/2)
            roof=z3.If(h+a/2-T>h,h+a/2-T,h)
            roof=z3.If(roof<H,roof,H)
            keep=z3.And(keep,(1+e)*roof*(L+e-a)<root)
        out[f"tag{i}{j}"]=keep
    return out


def log_bounds(x):
    u=(x-1)/(x+1)
    y=u
    lower=Q(0)
    for i in range(64):
        lower+=2*y/(2*i+1)
        y*=u*u
    return lower,lower+2*y/(129*(1-u*u))


def main():
    strips=read_strips()
    polys=list(map(vertices,strips))
    horizontal, slabs=horizontal_area(polys)
    shoelaces=[sum(cross(a,b) for a,b in edges(poly))/2 for poly in polys]
    assert all(s>0 for s in shoelaces) and sum(shoelaces)==horizontal
    expected=Q(731406180719663307115605995189047,2468936004617046720000000000000000)
    assert horizontal==expected
    print(f"{len(strips)} positive trapezoids, {slabs} exact horizontal bands, "
          f"{len(list(combinations(strips,2)))} interior pairs disjoint")
    print("horizontal union area = sum of polygon shoelaces =",horizontal)
    x,y=z3.Reals("physical_x physical_y")
    components=component_predicates(x,y)
    groups={}
    for i,((l,r,m,b,k,c),poly,area) in enumerate(zip(strips,polys,shoelaces),1):
        px=sum(v[0] for v in poly)/4
        py=sum(v[1] for v in poly)/4
        at_center=component_predicates(zq(px),zq(py))
        matches=[name for name,p in at_center.items() if z3.is_true(z3.simplify(p))]
        assert len(matches)==1,(i,matches)
        name=matches[0]
        s=z3.SolverFor("QF_NRA")
        s.add(zq(l)<x,x<zq(r),zq(m)*x+zq(b)<y,y<zq(k)*x+zq(c),
              z3.Not(components[name]))
        status=s.check()
        assert status==z3.unsat,(i,name,status,s.model() if status==z3.sat else s.reason_unknown())
        count,total=groups.get(name,(0,Q(0)))
        groups[name]=count+1,total+area
    for label,(count,area) in groups.items():
        print(f"entire interiors in {label}: {count} UNSAT complements; area {area}")
    lo,hi=log_bounds(1/horizontal)
    ln2lo,ln2hi=log_bounds(Q(2))
    scale=10**17
    low=isqrt((scale**2*4*lo/ln2hi).__floor__())
    high=1+isqrt((scale**2*4*hi/ln2lo).__floor__())
    assert Q(high,scale)<Q(26496375,10**7)
    print(f"coefficient strictly between {low}/{scale} and {high}/{scale}; below 2.6496375")


if __name__=="__main__":
    main()
