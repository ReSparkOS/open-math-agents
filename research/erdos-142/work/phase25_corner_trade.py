"""Measure a lower-corner deletion and a simultaneous shift of the whole shoulder.
At s=A+t remove only 0<x1-1/2<u and 0<t<v. The old upper walls stay fixed.
The minimum shoulder slope times v exceeds u, so old endpoints outside that
rectangle pay at least one of the two margins. Area is measured here; physical
row hypotheses require an independent check before claiming admissibility.
"""
from fractions import Fraction as F
import phase23_piecewise_capped as p
p.eps,p.C=F(0),p.C0
original=list(p.profile.slants)
def measure(v,trim=F(0)):
    p.eps,p.C=trim,p.C0+trim
    u=min(g for _,g in original)*v
    assert u<p.A-F(1,2) and p.A+v<p.B
    p.profile.slants=[(beta-u,g) for beta,g in original]
    lo,hi=p.measure(F(0))
    return lo-u*v,hi-u*v
def check_positive(v):
    trim=p.tile.eps
    u=min(g for _,g in original)*v
    lo,hi=measure(v,trim)
    counts=p.check_rows(p.tile,p.profile,lambda x,s:p.z3.Or(x>F(1,2)+u,s>p.A+v))
    den=10**12
    print("positive-trim area",int(lo*den),-int(-hi*den//1),"over",den)
    print("rational upper gain displacement",u,"height width",v,"trim",trim)
    print("excluded geometric failures",sum(counts.values()),counts)
if __name__=="__main__":
    baseline=measure(F(0))
    for size in (0,1,2,4,8,12,16,20,24,32,40):
        v=F(size,1024)
        lo,hi=measure(v)
        unit=10**12
        print(size,"/1024","area",(unit*lo).__floor__(),(unit*hi).__ceil__(),
              "gain",(unit*(lo-baseline[1])).__floor__(),(unit*(hi-baseline[0])).__ceil__(),"over",unit)
    check_positive(F(1,64))

