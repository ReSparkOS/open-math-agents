"""Replay generated inner polygons by direct quadratic inequalities and shoelace."""
from fractions import Fraction as F
from itertools import combinations

from phase13_rank_envelope import affine_cells
from phase9_refined_three_lift import build_cells
from phase9_three_lift_certificate import area, hull, interiors_overlap


def minimum(f):
    """Exact minimum of a polynomial of degree <=2 on the unit interval."""
    u,v,w = f(F(0)),f(F(1,2)),f(F(1))
    A = 2*(u-2*v+w)
    B = w-u-A
    assert f(F(1,3)) == A/9+B/3+u
    return min(u,w,u-B*B/(4*A)) if A>0 and 0 < -B < 2*A else min(u,w)


def check(cells):
    old = build_cells()[0][:5]
    tile = old[:]
    h,t,c,L,R = F(1,3),F(1,50),F(9,16),F(1,2),F(100043,100000)
    e = F(7,50)
    for l,r,u,v,s,z in cells:
        points = [(l,u),(r,v),(r,z),(l,s)]
        assert all(0<=a and F(1,60000)<=n<=h and a+n<=L for a,n in points)
        assert r<=F(1,3) or F(1,3)<=l
        def surplus(x,i,j):
            a,n = l+(r-l)*x,u+(v-u)*x
            A = min(a/2,F(1,6))
            endpoint = ((n,c-a),(e*n,t+L-a-n))[i]
            middle = ((h,c-A),(e*h,t+L-A-h))[j]
            return endpoint[0]*middle[1]-R*middle[0]*endpoint[1]
        assert any(all(minimum(lambda x: surplus(x,i,j))>=0 for j in range(2))
                   for i in range(2))
        poly = hull(((1-a)/2,(1-(L-a-n))/2) for a,n in points)
        assert len(poly) in (3,4)
        tile.append(poly)
    assert all(not interiors_overlap(x,y) for x,y in combinations(tile,2))
    return sum(map(area,tile))


if __name__ == '__main__':
    assert __debug__
    for k,decimal in [(1,2936606459),(2,2936887013),(8,2936988731)]:
        ans = check(affine_cells(k,True))
        assert F(decimal,10**10)<ans<F(decimal+1,10**10)
        print(f'{k} subdivisions: physical disjointness, all per-cell quadratic minima, '
              f'and shoelace area floor {decimal}/10000000000 verified')
