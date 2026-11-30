"""Exact geometry of a two-row obstruction below the balanced seam curve."""
from pathlib import Path
from fractions import Fraction as F
import re
import z3

Q=z3.RealVal
b=Q("62995820000019/76000000000000")
end=2*b-1
delta=Q("1/100000000")
X,Y,t=z3.Reals("X Y weight")
rx=(1+X)/2+delta
lx=(X-t*rx)/(1-t)
ry=(2*Y+(1-t)*delta)/(1+t)
ly=(ry-delta)/2
mid_old=(rx-X/2, Q("1/2")+ry-Y/2)
left_old=(lx+(1-rx)/2, Q("1/2")+ly-ry/2)

source=Path(__file__).with_name("HorizonCornerBase.lean").read_text(encoding="utf8")
cells=[tuple(map(Q,re.findall(r"\(([-\d/]+)\)",row)))
       for row in source.split("def cells :",1)[1].split("]",1)[0].splitlines() if "Cell.mk" in row]
assert len(cells)==18
def old(pt,i):
    x,y=pt
    a,r,m,h,n,k=cells[i]
    return z3.And(a<x,x<r,m*x+h<y,y<n*x+k,Q("13/50")*(x-Q("191/300"))<y)
def base(x,y):
    return z3.And(Q("1/2")<x,2*x+y<2*b,Q("1/100000000")<y,
                  y<Q("13/50")*(1+x-2*Q("191/300")))

domain=[Q("58/100")<=X,X<=Q("63/100"),Y>=Q("1/100000"),base(X,Y),
        2*X*(Y+Q("1/1000000"))<=(end-X)*(3*X-1),
        2*X-1-5*delta*X<t*X,t*X<2*X-1-4*delta*X]
facts={
    "interpolation and internal weight":z3.And(0<t,t<1,(1-t)*lx+t*rx==X,(1-t)*ly+t*ry==Y),
    "left retained base":base(lx,ly),
    "right retained base":base(rx,ry),
    "old partner of candidate in retained cell zero":old(mid_old,0),
    "old partner of right 11 lift in retained cell three":old(left_old,3),
    "first modular row":z3.And(mid_old[0]+X/2==rx,mid_old[1]+(1+Y)/2==ry+1),
    "second modular row":z3.And(left_old[0]+(1+rx)/2==lx+1,left_old[1]+(1+ry)/2==ly+1),
    "first chord strictly positive":mid_old[0]>X/2,
}
for name,claim in facts.items():
    solver=z3.SolverFor("QF_NRA")
    solver.add(*domain,z3.Not(claim))
    result=solver.check()
    if result!=z3.unsat:
        raise ValueError((name,result,solver.model() if result==z3.sat else solver.reason_unknown()))
    print("UNSAT:",name)

# A nonvacuous admitted-by-the-linear-guard example and an actual dyadic weight.
x0,y0=F(3,5),F(3,80)
ideal=(2*x0-1)/x0
den=2**28
t0=F(int((ideal-F(4,10**8))*den),den)
solver=z3.SolverFor("QF_NRA")
solver.add(*domain,X==Q(str(x0)),Y==Q(str(y0)),t==Q(str(t0)),Y>Q("4043129980003591/6441000000000000")-X)
assert solver.check()==z3.sat
print("PASS: physical obstruction at",x0,y0,"with dyadic weight",t0)
