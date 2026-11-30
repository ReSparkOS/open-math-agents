"""Rational area and coefficient check for a finite family of 128 activated poles."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import sqrt,log2
import runpy

root=Path(__file__).resolve().parent
data=runpy.run_path(str(root/"buffered_seam_referee.py"))
b,l,s=(data[k] for k in ("edge","end","linear"))
rho=F(100001,100000)
def area(a,bx,roofs,floors):
    cuts={a,bx}
    for (m,h),(n,j) in combinations(roofs+floors,2):
        if m!=n and a<(x:=F(j-h,m-n))<bx:cuts.add(x)
    edges=sorted(cuts)
    def value(x):
        return max(0,min(m*x+h for m,h in roofs)-max(m*x+h for m,h in floors))
    return sum((y-x)*(value(x)+value(y))/8 for x,y in zip(edges,edges[1:]))
roofs=[(-2,2*b),(F(13,50),F(13,50)*(1-2*F(191,300)))]
bottom=[(0,F(1,10**8))]
def band_mass(n):
    cuts=[F(1,2)+(l-F(1,2))*i/n for i in range(n+1)]
    total=area(l,b,roofs,bottom+[(-1,s)])
    for x,y in zip(cuts,cuts[1:]):
        p=(1-(x+y)/2)/2
        # The terminal third sheet uses this pole only on this interval.
        u=max(F(0),(b-p)/(F(1,2)-p)-2/rho)
        assert F(17,100)<p<F(1,4)
        assert rho*(b-p-u*(F(1,2)-p))<=2*(F(1,2)-p)
        rate=rho*(y-p)/((1+y)/2-p)
        total+=area(x,y,roofs,bottom+[(-1,s),(-rate,rate*l),(u,-u*p+F(1,10**9))])
    return total
rest=data["old_floor"]+2*area(F(1,2),b,roofs,bottom)
for n in (8,16,32,64,128):
    bound=rest+band_mass(n)
    print(n,round(float(bound),12),round(2*sqrt(log2(1/float(bound))),12))

assert bound>F("0.2989424782")
log_interval=data["log_interval"]
assert 4*log_interval(1/F("0.2989424782"))[1]/log_interval(F(2))[0]<F("2.639743")**2
print("PASS: rational area floor 0.2989424782 gives coefficient below 2.639743.")
