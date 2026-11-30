"""Check the G5 segment gadget against the actual fixed-trim witness, over all real t.

Run beside HorizonCornerBase.lean and HorizonCornerCurves.lean, or pass their directory.
Requires Python 3 and z3-solver. Each check asks for a counterexample over the reals.
"""
import re
import sys
from pathlib import Path
import z3

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent

def rationals(text):
    return [z3.RealVal(q) for q in re.findall(r"\((-?\d+(?:/\d+)?)\)", text)]

base = (root / "HorizonCornerBase.lean").read_text(encoding="utf-8")
raw_cells = re.findall(r"Cell\.mk((?:\s*\(-?\d+(?:/\d+)?\)){6})",
                       base.split("def cells :", 1)[1].split("]", 1)[0])
cells = [rationals(row) for row in raw_cells]
assert len(cells) == 18
curves = (root / "HorizonCornerCurves.lean").read_text(encoding="utf-8")
curve = rationals(re.search(r"def c1 : Cell := ⟨([^⟩]+)⟩", curves)[1])
assert len(curve) == 8

Q = z3.RealVal
L, H, e = Q("11/19"), Q("7/19"), Q("1/1000000000000")
t, u, v = z3.Reals("t u v")
s = t + 32*e
N = H-2*e
z = 2*t+e
common = [Q("7/50") <= t, t <= Q("3/20"),
          (L-s)*u == 2*(z-s)]

def line(w):
    return (s+w*(L-s)/2, N*(1-w/2)-3*e*w)

def lift(a_n, tag):
    a, n = a_n
    return ((1-a+tag)/2, (1-L+a+n)/2)

def crop(pt):
    x, y = pt
    return Q("13/50")*(x-Q("191/300")) < y

def cell(pt, index):
    x,y = pt
    l,r,m,b,M,B = cells[index]
    return z3.And(l<x, x<r, m*x+b<y, y<M*x+B, crop(pt))

def sector1(pt):
    x,y = pt
    l,r,M,B,m,b,g,pole = curve
    return z3.And(l<x,x<=r,0<x+pole,(m*x+b-y)*(x+pole)<g,y<M*x+B,crop(pt))

def check(name, claim, extra=()):
    solver = z3.SolverFor("QF_NRA")
    solver.add(*common, *extra, z3.Not(claim))
    result = solver.check()
    if result != z3.unsat:
        raise ValueError(f"{name}: {result}: " + (
            str(solver.model()) if result == z3.sat else solver.reason_unknown()))
    print(f"UNSAT  {name}")

A = lift((t,N),1)
next_A = lift(line(Q(0)),1)
B = lift(line(Q(1)),1)
Z0, Z1 = lift(line(u),0), lift(line(u),1)
old0 = (2*A[0]-Z0[0]-1, 2*A[1]-Z0[1])
old1 = (2*B[0]-next_A[0], 2*B[1]-next_A[1])
x,y = lift(line(v),1)
seams = (x == Q("17/19"), x == Q("63/76"), x+y == Q("101/76"))

check("unique interior parameter (L-s positive)", z3.And(0<L-s,0<u,u<1))
check("old anchor of the zero-tag row, base cell 0", cell(old0,0))
check("old anchor of the odd-tag row, base cell 3", cell(old1,3))
check("starting and ending tops, base cell 10", z3.And(cell(A,10),cell(next_A,10)))
check("far end of segment, base cell 7", cell(B,7))
check("zero lift of the interior point, reciprocal sector 1", sector1(Z0))
check("odd lift of the interior point", z3.Or(*[cell(Z1,i) for i in [7,8,9,10]]))
check("segment covered outside three lines",
      z3.Or(*seams,*[cell((x,y),i) for i in [7,8,9,10]]), [0<=v,v<=1])
check("each seam intersects the segment in at most one point",
      z3.And(lift(line(Q(0)),1)[0]!=lift(line(Q(1)),1)[0],
             sum(lift(line(Q(0)),1))!=sum(lift(line(Q(1)),1))))
