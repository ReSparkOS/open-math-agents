"""Exact old-side price of an arbitrary uniform shoulder displacement.
Usage: python work/phase25_active_corner.py (requires project's phase23 area oracle).
"""
from fractions import Fraction as F
from itertools import combinations
import phase23_piecewise_capped as p
OLD=tuple(p.profile.slants)
def ell(n):
    return min(b+g*(n-p.h) for b,g in OLD)
def active_intervals():
    lines=[(b-g*p.h,g) for b,g in OLD]
    out=[]
    for lo,hi,(b,g) in p.cells(lines,p.h,p.H):
        if out and (b,g)==out[-1][2:]:
            out[-1]=(out[-1][0],hi,b,g)
        else: out.append((lo,hi,b,g))
    return out

def cost(delta,eps=F(0)):
    # The physical upper cap lies above the target shoulder on [h,H], so the
    # high slices all have nonempty open a intervals.
    assert 0<=delta<ell(p.h) and delta<p.A-F(1,2)
    assert ell(p.H)<p.L-p.H and ell(p.H)<F(1,2)
    # a_p=x+1/2 ranges over (1/2,min(1,A+t)), so x < A−1/2+t.
    # Our upper bound delta < A−1/2 makes this clipping immaterial.
    area=support=F(0)
    for nlo,nhi,b,g in reversed(active_intervals()):
        tl,tr=p.H-nhi,min(p.H-nlo,p.H-p.h-eps)
        intercept=delta-eps-ell(p.H)+b+g*p.H
        tr=min(tr,intercept/g)
        if tl<tr:
            area+=(tr-tl)*(intercept-g*(tl+tr)/2)
            support+=tr-tl
    return area,support

def measure(delta,eps=F(0)):
    p.eps,p.C=eps,p.C0+eps
    p.profile.slants=[(b-delta,g) for b,g in OLD]
    try: lo,hi=p.measure(F(0))
    finally:p.profile.slants=list(OLD)
    area,support=cost(delta,eps)
    return lo-area,hi-area,area,support

def rational_bound(label,t):
    u=10**12
    print(label, (t*u).__floor__(), (t*u).__ceil__(), "over",u)

if __name__=="__main__":
    import sys
    for a,b,c,g in active_intervals():
        print("Segment:",a,b,"slope",g)
    gmin=min(g for _,g in OLD)
    for i in range(8,61,2):
        delta=gmin*F(i,1024)
        lo,hi,area,support=measure(delta)
        if i==16: assert area==delta*F(1,64)/2
        print(i,"/1024",float(delta),float(lo),float(area),float(support),flush=True)
