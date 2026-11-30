"""Joint certificate for a three-support old slant and a capped pole, eps=1e-9."""

from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import isqrt
from phase23_clipped_pole import integrated_corner, L, d, xi, cap, C0, D
from phase23_piecewise_slant import Slants
from phase23_slant_parameter_certificate import check_rows, Tile, logrange, z3


eps = F(1, 10**9)
tile = Tile(d, L, xi, F(23, 42), F(33, 29), eps)
profile = Slants(tile, (F(1, 48), F(3, 32), F(1, 6)))
A, B, c, h, T, scale_D, H, K, _, _, pole = tile.derive()
assert (D, C0) == (scale_D, pole)
C, half = C0+eps, F(1, 2)


def cells(lines, left, right):
    cuts = {left, right}
    for (u, v), (x, y) in combinations(lines, 2):
        if y!=v:
            t = (u-x)/(y-v)
            if left<t<right:
                cuts.add(t)
    cuts = sorted(cuts)
    for l,r in zip(cuts,cuts[1:]):
        mid = (l+r)/2
        yield l,r,min(lines,key=lambda p:p[0]+p[1]*mid)


def clipped_rows():
    with redirect_stdout(StringIO()):
        cases = check_rows(tile, profile)
    assert sum(cases.values())==211
    print("Actual tangent (intercept, slope) pairs:", *profile.tangents)
    print("Three-support physical and baseline score systems, all UNSAT:", cases)
    ev, en, mv, mn = z3.Reals("end_a end_n mid_a mid_n")
    z = D+2*mn
    def phi(a, P):
        return P-z3.If(a>cap,a,cap)
    def box(a,n):
        return z3.And(a>0,a<half,n>eps,n<H,a+n<L)
    def roof(a,n):
        return z3.Or(n<h,a>profile.left(n))
    def rule(a,n):
        return (1+eps)*profile.roof(a/2)*phi(a,C)<n*phi(a/2,C)
    geom = [box(ev,en),box(mv,mn)]
    def no(label, *assertions):
        s = z3.SolverFor("QF_NRA")
        s.add(*assertions)
        result = s.check()
        assert result == z3.unsat, (label,result,s.model() if result==z3.sat else "")
    no("upper mixed", *geom, en>2*mn, en*(C0-mv)>=mn*(C0-ev),
       en*phi(mv,C0)<mn*phi(ev,C0))
    no("lower mixed", *geom, roof(ev,en), en>z, mn<K,
       z3.Or(mn*(C0-cap)<z*phi(mv,C0),
             z3.And(z>h,mn*phi(profile.left(z),C0)<z*phi(mv,C0))),
       en*phi(mv,C0)<mn*phi(ev,C0))
    no("finite margin", *geom, en>2*mn, en*phi(mv,C0)>=mn*phi(ev,C0),
       en*phi(mv,C)<(1+eps)*mn*phi(ev,C))
    no("zero mixed", *geom, roof(mv,mn), rule(ev,en), 2*mv<ev,
       en*phi(mv,C)<(1+eps)*mn*phi(ev,C))
    no("no clipped zero in the corner", box(ev,en), rule(ev,en), en<=K)
    print("Five additional symbolic counterexample queries: all UNSAT.")


def old_area():
    # Old original sections are strictly interior throughout each affine cell.
    lines = [(xi*(l+2*m*c),-2*xi*m) for l,m in profile.tangents]
    for l,r,(u,v) in cells(lines,B+eps,c):
        for s in (l,r):
            tau=u+v*s
            low, high = F(3,2)+eps-tau-s, s-half+tau
            assert max(0,s-1)<low<min(half,s-half)
            assert max(half,s-1)<high<min(s,1)
            assert half-low+1-high==half-eps
    return (F(1,4)-(A-half)**2)/2+(c-1)/2-eps/2-eps*(c-B-eps)


def measure(x):
    sections = profile.roof_intervals()
    assert sections[0][0]==0 and sections[0][1]>2*x
    total = sum((r-l)*(b+s*(l+r)/2) for l,r,s,b in sections)
    lower = upper = F(0)
    for p,q,s,b in sections:
        l,r,s = 2*p,min(half,2*q),s/2
        if l>=r:
            continue
        edges = sorted({l,r,*[t for t in (x,2*x) if l<t<r]})
        for v,w in zip(edges,edges[1:]):
            if w<=x:  # Both denominators capped.
                val = (w-v)*(b+s*(v+w)/2)
                lower+=val
                upper+=val
            elif w<=2*x:  # Only the middle denominator capped.
                val = (C*b*(w-v)+(C*s-b)*(w*w-v*v)/2-s*(w**3-v**3)/3)/(C-x)
                lower+=val
                upper+=val
            else:
                poly = (w-v)*(2*(b+s*C)+s*(v+w))
                coeff = 2*C*(b+2*s*C)
                lo,hi = logrange((C-v/2)/(C-w/2))
                lower+=poly-max(coeff*lo,coeff*hi)
                upper+=poly-min(coeff*lo,coeff*hi)
    # Untrimmed zero lower boundary never exceeds the roof: R(a)/phi(a)
    # is nondecreasing on every listed section and is continuous.
    for l,r,s,b in sections:
        assert s>=0 or s*C+b>=0
        if l<x:
            assert s==0
    zero_lo = total-(1+eps)*upper
    zero_hi = total-(1+eps)*lower+eps*H/2

    mid = (h-D)/2
    cut_lo,cut_hi = integrated_corner(eps,mid,x,F(0))
    tall = [(beta+g*(D-h),2*g) for beta,g in profile.slants]
    for l,r,(base,growth) in cells(tall,mid,K):
        assert base+growth*l>=x and 0<growth
        assert base+growth*l==profile.left(D+2*l)
        assert base+growth*r==profile.left(D+2*r)
        low,high = integrated_corner(l,r,base,growth)
        cut_lo+=low
        cut_hi+=high
    odd_lo = total-eps/2-cut_hi
    odd_hi = total-eps/2-cut_lo
    old = old_area()
    return old+(2*odd_lo+zero_lo)/4, old+(2*odd_hi+zero_hi)/4


def main():
    clipped_rows()
    reference_lo,reference_hi = measure(F(0))
    lo,hi = measure(cap)
    assert lo>reference_hi
    assert (1+20_000_000_000*eps)*(C-half)/(C-cap)>F(5,2)
    unit = 10**12
    print("Unclipped area:", (unit*reference_lo).__floor__(), (unit*reference_hi).__ceil__(), "over",unit)
    print("Capped area:", (unit*lo).__floor__(), (unit*hi).__ceil__(), "over",unit)
    print("Capped minus unclipped area: at least", (unit*(lo-reference_hi)).__floor__(), "over",unit)
    # Round the area outward first to keep the final logarithms compact.
    lo,hi = F((lo*unit).__floor__(),unit),F((hi*unit).__ceil__(),unit)
    log2lo,log2hi = logrange(F(2))
    L1,L2 = logrange(1/hi)[0],logrange(1/lo)[1]
    k_lo = isqrt((unit**2*4*L1/log2hi).__floor__())
    k_hi = isqrt((unit**2*4*L2/log2lo).__floor__())+1
    assert F(k_hi,unit)<F("2.6495241626")
    print("Capped coefficient:",k_lo,k_hi,"over",unit)


if __name__ == "__main__":
    main()
