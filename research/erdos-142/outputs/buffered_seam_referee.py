"""Exact checks for the new strip on the outer, record-setting seam.

Run with Python and z3-solver. The log enclosure uses rational arithmetic.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re
import z3

Q = z3.RealVal
b = Q("62995820000019/76000000000000")
s = Q("4043129980003591/6441000000000000")
l = 2*b-1
rho = Q("10009/10000")
x,y,X,Y = z3.Reals("middle_x middle_y end_x end_y")
p0,p1 = Q("17/100"),Q("19/100")
def base(u,v):
    return z3.And(u>Q("1/2"),2*u+v<2*b,v>Q("1/100000000"),
                  v<Q("13/50")*(1+u-2*Q("191/300")))
def curved(p):
    return Y*((1+X)/2-p)>rho*(l-X)*(X-p)
bottom = Q("51/1000")-Q("58/100")*(X-Q("58/100"))
band = z3.And(Q("58/100")<X,X<Q("59/100"),bottom<Y,Y<bottom+Q("3/10000"))
def check(name, assumptions, conclusion):
    test=z3.SolverFor("QF_NRA")
    test.add(*assumptions,z3.Not(conclusion))
    result=test.check()
    if result != z3.unsat:
        raise AssertionError((name,result,test.model() if result==z3.sat else test.reason_unknown()))
    print("UNSAT:",name)

check("added strip, old exclusion and both new margins",[band],
      z3.And(base(X,Y),Y>s-X,z3.Not(curved(p0)),curved(p1),Y>Q("11/100")*(X-p1)))
check("old exceptional endpoints also satisfy new gate",[base(X,Y),curved(p0)],curved(p1))
ratio_gain = rho*y*(X-p1)<=Y*(x-p1)
check("vertical branch above activation",[base(x,y),base(X,Y),Y>=2*y,y>(x-p1)/10],ratio_gain)
check("exceptional branch",[base(x,y),base(X,Y),curved(p1),2*x>=1+X,y<=l-X],ratio_gain)
check("subtracting activation preserves multiplicative gap",
      [x>0,Y>=rho*x,x>Q("1/10")],Y-Q("1/10")>=rho*(x-Q("1/10")))

def log_interval(t, terms=64):
    q=(t-1)/(t+1)
    assert 0<q<1
    lower=2*sum(q**(2*i+1)/(2*i+1) for i in range(terms))
    return lower, lower+2*q**(2*terms+1)/((2*terms+1)*(1-q*q))
gain=F(1,100)*F(3,10000)/4
theta=F("0.2989257505675837")+gain
lo,hi=log_interval(1/theta)
dl,dh=log_interval(F(2))
scale=10**12
lower=isqrt(int(4*lo/dh*scale**2))
upper=isqrt(int(4*hi/dl*scale**2))+1
assert upper-lower==1
print("Physical area added:",gain,"; certified area floor:",theta)
print("Coefficient bracket in trillionths:", lower,upper)

# A second comparison charges identical old area and encloses the *whole*
# previous curved third sheet. Integrate piecewise-affine guards exactly.
edge=F(62995820000019,76000000000000)
end=2*edge-1
linear=F(4043129980003591,6441000000000000)
pole=F(17,100)
rhoq=F(10009,10000)
def slab(lo,hi,ratio):
    roofs=[(-2,2*edge),(F(13,50),F(13,50)*(1-2*F(191,300)))]
    floors=[(0,F(1,10**8)),(-1,linear)]
    if ratio is not None:
        floors.append((-ratio,ratio*end))
    lines=roofs+floors
    cuts={lo,hi}
    for m,h in lines:
        for n,j in lines:
            if m!=n:
                u=F(j-h,m-n)
                if lo<u<hi:
                    cuts.add(u)
    def height(u):
        return max(0,min(m*u+h for m,h in roofs)-max(m*u+h for m,h in floors))
    edges=sorted(cuts)
    return sum((v-u)*(height(u)+height(v))/2 for u,v in zip(edges,edges[1:]))/4

def third_sheet(parts,right_bound):
    edges=[F(1,2)+(end-F(1,2))*i/parts for i in range(parts+1)]
    result=slab(end,edge,None)
    for u,v in zip(edges,edges[1:]):
        point=v if right_bound else u
        ratio=rhoq*(point-pole)/((1+point)/2-pole)
        result+=slab(u,v,ratio)
    return result

old16=third_sheet(16,True)
oldlo=third_sheet(256,True)
oldhi=third_sheet(256,False)
assert old16<oldlo<oldhi<oldlo+gain
strong_theta=theta+oldlo-old16
assert strong_theta>F("0.29893118")
floor_theta=F("0.29893118")
up=log_interval(1/floor_theta)[1]
assert 4*up/dl<F("2.639783862211")**2
print("256-slab area floor exceeds 0.29893118; coefficient < 2.639783862211.")
margin=oldlo+gain-oldhi
print("New floor minus previous whole-sheet upper enclosure exceeds",
      F(int(margin*10**12),10**12))

def rational_cells(filename):
    source=Path(__file__).with_name(filename).read_text(encoding="utf8")
    section=source.split("def cells :",1)[1].split("]",1)[0]
    return [tuple(map(F,re.findall(r"\(([-\d/]+)\)",line)))
            for line in section.splitlines() if ".mk " in line]

def cell_area(cell):
    a,b,m,h,n,j=cell
    return (b-a)*((n-m)*(a+b)+2*(j-h))/2

prev=rational_cells("HorizonGateMass.lean")
current=rational_cells("BufferedSeamMass.lean")
assert len(prev)==19 and len(current)==20
assert sum(map(cell_area,prev[4:]))==old16
old_floor=F("0.2962808230370959")-F(34322888888888890209,2000000000000000000000)
assert old_floor+sum(map(cell_area,current))>floor_theta
print("The supplied 19 and 20 Lean trapezoids agree with the area accounting.")
