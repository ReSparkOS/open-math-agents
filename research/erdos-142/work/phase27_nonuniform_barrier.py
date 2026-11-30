"""Exact barrier for independent shifts of the three fixed shoulder supports.

The profile is calibrated in precisely the original way, with both old upper
polygons retained. The lower-old deletion may be arbitrary provided it rules
out every old+old row with middle on the new sheets. All areas are limiting
(zero trim). Rational interval integration is reused solely for scalar slices.
"""
from fractions import Fraction as F
from functools import lru_cache

from phase25_active_corner import OLD, active_intervals, ell, measure, p


width = p.H-p.h
xmin = p.A-F(1,2)
gmin,gmax = min(g for _,g in OLD),max(g for _,g in OLD)
ref = F(296865935,10**9)
# A strict upper bound even after all the independent shifts have been made.
barrier = F(296940,10**6)
start = F(9,100)


def maximal_excursion():
    # For m=min(ell-l), the integral of ell-l-m is dominated by B(t), where
    # t is a minimizer. B is convex since ell is concave; check its two ends.
    lines = active_intervals()
    left = sum((g-gmin)*(r-l)*(p.H-(l+r)/2) for l,r,_,g in lines)
    right = sum((gmax-g)*(r-l)*((l+r)/2-p.h) for l,r,_,g in lines)
    return F(3,4)*max(left,right)


def possibly_recovered_guard():
    # If a profile moves inward, only this portion of the original odd
    # lower guard can disappear. z=D+2m <= h uses a profile-independent guard.
    t=(p.h-p.D)/2
    return sum(p.integrated_corner(l,r,b,g)[1]
               for l,r,(b,g) in p.cells([(b+g*(p.D-p.h),2*g) for b,g in OLD],t,p.K))/2


@lru_cache(None)
def scalar_upper(d):
    return measure(d)[1]


def small_shift_upper(extra):
    # For l<=d<=r, old deletions can only grow. Higher roofs and stronger
    # guards can add no points except in the newly exposed support, whose
    # total area in all tags is at most 3*(H-h)*(r-l)/4.
    leaves=[]
    def visit(l,r):
        top=scalar_upper(l)+F(3,4)*width*(r-l)+extra
        if top<barrier:
            leaves.append(top)
            return
        if r-l<F(1,10**7):
            raise AssertionError('failed interval upper bound')
        m=(l+r)/2
        visit(l,m)
        visit(m,r)
    visit(F(0),start)
    return len(leaves),max(leaves)


def large_shifts():
    # For delta >= start the forced deletion already seen at n=H
    # grows at least as fast as the remaining sheet support can grow.
    top=ell(p.H)
    assert 0 < start < xmin < top < F(1,2)
    assert start < ell(p.h)
    assert ell(p.H) < p.L-p.H
    assert xmin+width < F(1,2)
    cuts={start,top}
    for t in [width*gmax,xmin,top-gmin*width]:
        if start<t<top:
            cuts.add(t)
    gaps=[]
    for d in cuts:
        forced_rate=min(width,d/gmax)-max(F(0),(d-xmin)/(1+gmin))
        growth=F(3,4)*min(width,(top-d)/gmin)
        gaps.append(forced_rate-growth)
    assert min(gaps)>0
    # The gap is piecewise linear between these tested breakpoints.
    return min(gaps)


def main():
    excursion=maximal_excursion()
    inward=scalar_upper(F(0))+possibly_recovered_guard()+excursion
    assert inward < barrier
    leaves,upper=small_shift_upper(excursion)
    margin=large_shifts()
    high=scalar_upper(start)+excursion
    bound=max(inward,upper,high)
    assert bound<barrier<ref+F(1,10000)
    scale=10**12
    print('max extra profile area, upper trillionths',-(-excursion*scale//1))
    print('all nonpositive scalar displacements, upper trillionths',-(-inward*scale//1))
    print('scalar interval count',leaves,'upper trillionths',-(-upper*scale//1))
    print('large scalar displacement derivative margin',margin)
    print('large scalar displacement upper trillionths',-(-high*scale//1))
    print('all signed shift vectors, upper trillionths',-(-bound*scale//1))
    print('strict requested ceiling',ref+F(1,10000))


if __name__=='__main__':
    main()

