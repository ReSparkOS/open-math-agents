"""Exact geometry and constants for arbitrary deletions from limiting EHPS T."""
from fractions import Fraction as F
from itertools import product
from torus_polygons import area, cut, hull, rect, scale, source_regions, subtract


def run():
    low, right, left=source_regions()
    tile=[low,right,left]
    assert sum(map(area,tile))==F(7,24)
    hole=[rect()]
    for poly in tile:
        for i,j in product(range(2),repeat=2):
            image=scale(poly,2,(-i,-j))
            hole=[piece for old in hole for piece in subtract(old,image)]
    assert len(hole)==1
    k=hole[0]
    assert set(k)=={(F(5,6),1),(1,F(5,6)),(1,1)}
    assert area(k)==F(1,72)

    # Common subrectangle of every ordinary half-box meeting K; inside
    # it the given polygon admits both a left and a right lift.
    common=rect(F(1,2),F(5,6),F(1,2),F(5,6))
    r=cut(common,[(1,1,F(4,3)),(2,1,2)])
    assert area(r)==F(7,144)
    assert not subtract(scale(r,F(1,2),(F(0),F(1,2))),left)
    assert not subtract(scale(r,F(1,2),(F(1,2),F(0))),right)

    # E is the open triangle with 2*(1-u)+(1-v)<1/6.
    e=cut(rect(),[(2,1,F(17,6))])
    assert area(e)==F(1,144) and not subtract(e,k)
    def paired(w):
        u,v=w
        a=(v-F(5,6))/2
        p=((u-a)/2,(v+F(1,2))/2)
        q=((u+a)/2,(v-F(1,2))/2)
        assert tuple(x+y for x,y in zip(p,q))==w
        assert (2*p[1]-v)%1==(2*q[1]-v)%1==F(1,2)
        return p,q
    p,q=(hull(list(t)) for t in zip(*(paired(w) for w in e)))
    assert not subtract(p,left) and not subtract(q,low)
    assert area(p)==area(q)==area(e)/4
    assert max(x for x,y in p)<=F(1,2)<=min(x for x,y in q)

    ordinary_no_hole=F(1,16)
    ordinary_with_hole=F(1,16)+3*area(k)/4-area(r)/4
    assert ordinary_with_hole==F(35,576)<ordinary_no_hole
    ordinary=F(7,48)+ordinary_no_hole/6
    wrapped=F(7,48)+(F(1,16)+3*(area(k)-area(e))/4)/6
    assert ordinary==F(5,32) and wrapped==F(181,1152)
    assert ordinary**2 < wrapped**2 < F(7,24)**3
    print('Hole and double-covered region:',area(k),area(r))
    print('Additional independently charged region:',area(e))
    print('Ordinary half-box volume cap:',ordinary)
    print('Wrapping half-box volume cap:',wrapped)


if __name__=='__main__':
    assert __debug__, 'Run with assertions enabled.'
    run()
