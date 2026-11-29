"""Rational certificate for the simultaneous low/high donor-zone barrier."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from torus_polygons import add, area, cut, rect, scale, source_regions, subtract


def pieces(a,b):
    low,right,left=source_regions()
    return [cut(low,[(1,1,F(2,3)+a)]),
            cut(right,[(-1,-1,-F(17,12)+b)]),
            cut(left,[(-1,-1,-F(17,12)+b)])]


def full_hole(tiles):
    parts=[rect()]
    for x,z in combinations_with_replacement(tiles,2):
        p=add(x,z)
        for dx,dy in product((-1,0),repeat=2):
            obstacle=scale(p,1,(dx,dy))
            parts=[new for old in parts for new in subtract(old,obstacle)]
    return parts


def check(a,b):
    lower,upper=F(11,6)-2*b,F(11,6)+a
    tiles=pieces(a,b); hole=full_hole(tiles)
    # The subtraction creates convex pieces with disjoint interiors. If each
    # lies in the proposed strip and their areas exhaust it, equality is exact
    # up to null boundaries. Fractions below are in the ordinary unit square.
    assert all(lower<=x+y<=upper for polygon in hole for x,y in polygon)
    size=sum((area(p) for p in hole),F(0))
    assert size==((2-lower)**2-(2-upper)**2)/2
    d_low=a/6+a*a/2; d_high=b/6+b*b
    assert F(7,24)-sum(map(area,tiles))==d_low+d_high
    assert size==d_low-a*a+2*d_high
    return size


def main():
    # The extreme corner alone is used by the continuum proof on the complete
    # parameter rectangle. Other cases cross-check the public area identity.
    assert check(F(1,12),F(1,6))==F(35,288)
    for a,b in product((F(0),F(1,48),F(1,24),F(1,12)),(F(0),F(1,24),F(1,12),F(1,6))):
        check(a,b)
    big= cut(rect(),[(1,1,F(11,6)),(-1,-1,-F(23,12))])
    for x,y in big:
        u,v=x-F(1,3),y-F(5,6)
        assert F(1,2)<=u<=1 and 0<=v<=1 and F(2,3)<=u+v<=F(3,4)
    print('fixed core holes occupy 35/288; all 16 complete sumsets agree with the strip formula')
    print('extreme donating areas, low/high:',F(5,288),F(1,18))


if __name__=='__main__': main()
