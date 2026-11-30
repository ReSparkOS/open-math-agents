from fractions import Fraction as F
from phase25_active_corner import OLD,ell,measure,cost,p
delta=F(33,1024)*min(g for b,g in OLD)
eps=p.tile.eps
p0=F(0)
for e in (p0,eps):
 lo,hi,price,support=measure(delta,e)
 den=10**12
 print("trim",e,"optimal-cut area enclosure",int(lo*den),-int(-hi*den//1),"over",den)
 print("deletion cost",float(price),"marginal price",float(support))
 rectPrice=delta*F(33,1024)/2
 print("gain over single-slope triangle",float(rectPrice-price))
p.profile.slants=[(b-delta,g) for b,g in OLD]
def keep(x,s):
 t=s-p.A
 return p.z3.Or(t>p.H-p.h-eps,*[x-F(1,2)>delta-eps-ell(p.H)+b+g*(p.H-t-p.h) for b,g in OLD])
counts=p.check_rows(p.tile,p.profile,keep)
print("real counterexample queries",sum(counts.values()),"all UNSAT")
p.profile.slants=list(OLD)
