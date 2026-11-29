"""Exact geometry, height constants and volume of the widened EHPS extension."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from torus_polygons import add, area, cross, cut, rect, restrict, scale, source_regions


def overlap(first, second):
    region = first
    for a, b in zip(second, second[1:]+second[:1]):
        region = restrict(region, lambda p: cross(a,b,p))
    return area(region)


def main():
    L, epsilon, eta, C = F(1,6), F(1,60), F(1,60000), F(1,2)
    low, high = F(11,6), F(11,6)+epsilon
    target = cut(rect(), [(1,1,low),(-1,-1,-high)])
    tile = source_regions(eps=epsilon)
    for first, last in combinations_with_replacement(tile,2):
        sums = add(first,last)
        for i,j in product(range(2), repeat=2):
            assert overlap(target,scale(sums,1,(-i,-j))) == 0
    hole = area(target)
    assert hole == L*epsilon-epsilon**2/2 == F(19,7200)
    planar = sum(map(area,tile))
    assert planar == F(4063,14400)

    # An old point in a return row with odd-tag endpoint can only have
    # the ordinary sum 17/12 + n_middle - n_endpoint/2.
    old_ceiling = F(17,12)
    assert old_ceiling+epsilon-1 < F(2,3)
    assert old_ceiling-epsilon/2+1 > 2
    # With an 00 endpoint both reflected coordinates stay in (0,1), and
    # the only tile polygon possible has first coordinate above 1/2.
    assert 0 < F(1,2)-L < F(1,2)+L/2 < 1
    assert F(1)-L/2+epsilon < F(7,6)

    amin, amax, nmin = F(1,12), F(1,8), F(1,64)
    assert amax+epsilon < L and eta < nmin
    odd_ratio = 2*(C-L)/C
    # (C-a/2)/(C-a) is increasing for a<C.
    extra_ratio = nmin/epsilon*(C-amin/2)/(C-amin)
    assert min(odd_ratio,extra_ratio) == F(33,32)
    assert (C-L)/C * min(odd_ratio,extra_ratio)**48 >= F(5,2)
    kept_odd = area(cut(target, [(1,1,low+eta)]))
    extra = (amax-amin)*(epsilon-nmin)
    assert kept_odd == hole - L*eta + eta**2/2 and extra == F(1,23040)
    upper = (2*kept_odd+extra)/4
    volume = (planar+upper)/2
    assert volume == F(4082136251,28800000000)
    assert volume-planar/2-hole/4 == F(15139,3200000000)
    assert planar/2+hole/6 < volume < F(7,48)
    print('Old footprint:',planar,'; certified sumset hole:',hole)
    print('Upper footprint:',upper,'; width: 1/2; volume:',volume)
    print('Gain relative to the 1/6 construction on the same tile:',
          (volume-planar/2)/(hole/6))


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    main()
