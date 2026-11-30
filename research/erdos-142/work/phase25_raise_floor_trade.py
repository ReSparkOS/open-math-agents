"""Measure a trade that removes a floor band of the lower old polygon.

The two upper old polygons stay fixed. The guaranteed empty strip grows by
the width of the removed level interval; its shoulder and zero-sheet roof
are rebuilt from the enlarged strip before measuring the limiting shape.
This script computes candidate areas, independently of the height question.
"""
from fractions import Fraction as F
import phase23_piecewise_capped as p

floor0, strip0 = p.A, p.h

def measure(removed):
    p.eps, p.C = F(0), p.C0
    p.A = floor0 + removed
    p.h = p.profile.h = strip0 + removed
    assert p.h < p.H and p.A < p.B
    return p.measure(F(0))

if __name__=="__main__":
    baseline = measure(F(0))
    for q in [0,1,2,4,8,12,16,24,32,40,48,64,80,96]:
        alpha=F(q,1024)
        lo,hi=measure(alpha)
        den=10**12
        def bounds(a,b):return (a*den).__floor__(),(b*den).__ceil__()
        print(q,"/1024","area",*bounds(lo,hi),"gain",*bounds(lo-baseline[1],hi-baseline[0]),"over",den)

