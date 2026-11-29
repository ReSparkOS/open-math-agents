"""Independent standard-library audit of the 5/4 cutoff and its enlarged wedge."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def hull(points):
    pts = sorted(set(points))
    def chain(items):
        out = []
        for p in items:
            while len(out)>=2 and det(out[-2],out[-1],p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    return chain(pts)+chain(reversed(pts)) if len(pts)>=3 else []


def clip(poly,cond):
    out = []
    for p,q in zip(poly,poly[1:]+poly[:1]):
        a,b = cond(p),cond(q)
        if a >= 0:
            out.append(p)
        if a*b < 0:
            out.append(tuple((a*y-b*x)/(a-b) for x,y in zip(p,q)))
    return hull(out)


def polygon(halfplanes):
    poly = [(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    for a,b,c in halfplanes:
        poly = clip(poly,lambda p:a*p[0]+b*p[1]+c)
    return poly


def area(poly):
    return sum((p[0]*q[1]-p[1]*q[0] for p,q in zip(poly,poly[1:]+poly[:1])),F(0))/2


def main():
    e,eta,c,L,N,C = F(1,10**6),F(1,60000),F(5,4),F(1,2),F(1,3),F(21,20)
    bottom = 2*c-1
    assert (bottom,2-bottom,F(11,6)-bottom) == (F(3,2),L,N)
    low = [(1,0,-F(1,2)),(1,1,-F(2,3)),(-1,-1,F(7,6))]
    upper = [(1,1,-F(7,6)-e),(-1,-1,c)]
    pieces = [polygon(low),polygon(upper+[(1,0,-F(1,2)),(0,-1,F(1,2))]),
              polygon(upper+[(-1,0,F(1,2)),(0,1,-F(1,2)),(2,1,-F(3,2)-e)])]
    base = sum(map(area,pieces))
    assert base == F(2124994750009,9000000000000)
    # Verify the entire open sumset hole using convex polygon clipping.
    V = polygon([(1,1,-bottom),(-1,-1,F(11,6))])
    assert area(V) == F(1,9)
    for A,B in combinations_with_replacement(pieces,2):
        for i,j in product((0,1), repeat=2):
            sums = hull([(a+u-i,b+v-j) for a,b in A for u,v in B])
            intersection = V
            for p,q in zip(sums,sums[1:]+sums[:1]):
                intersection = clip(intersection,lambda m:det(p,q,m))
            assert area(intersection) == 0
    # In an odd-tag mixed return, the only representative of its nominal
    # level inside (2/3,c) is the stated one.
    assert c+N-1 == F(7,12) < F(2,3) and c-N/2+1 == F(25,12) > 2
    # For 00 endpoints both unwrapped coordinates are strictly between 0
    # and 1, even at this extremal (open) choice L=1/2.
    assert F(1,2)-L == 0 and F(1,2)+L/2 < 1
    assert 1-L/2+N == F(13,12) < F(7,6)

    # Here coordinates of polygons are (a,n).
    strip = [(1,0,0),(0,1,-eta),(0,-1,N),(-1,-1,L)]
    odd = area(polygon(strip))
    first_wedge = [(1,0,-F(1,100)),(F(3,20),1,-N)]
    zero = area(polygon(strip+first_wedge))
    # Larger wedge stitched at a=1/8. A shared edge has zero area.
    stitched = (area(polygon(strip+first_wedge+[(-1,0,F(1,8))]))
                +area(polygon(strip+[(1,0,-F(1,8)),(F(1,6),1,-N)])))
    assert (odd,zero,stitched) == (F(266646667,2400000000),
                                   F(49847,20400000),F(38017,14400000))
    initial = base + (2*odd+zero)/4
    improved = base + (2*odd+stitched)/4
    assert initial == F(22358868192889,76500000000000)
    assert initial-F(7,24) == F(46368192889,76500000000000)
    assert improved-initial == F(77,1566720)
    assert improved == F(657724351721,2250000000000)
    assert improved-F(7,24) == F(1474351721,2250000000000)

    # For f=n/(C-a), the lower bound on the relative 00 margin has
    # numerator a*(1/2-t*C)+t*a²/2 if n>N*(1-t*a).
    for amin,t in [(F(1,100),F(9,20)),(F(1,8),F(1,2))]:
        coeff = F(1,2)-t*C+t*amin/2
        assert coeff > 0 and amin*coeff/C >= F(1,4000)
    assert 2*(C-L)/C > 1+F(1,4000)
    rank_ratio = (C-L)/C * sum(comb(10000,i)*F(1,4000)**i for i in range(3))
    assert rank_ratio == F(233189,67200) > F(5,2)
    print('Area at 5/4:',initial,'; excess:',initial-F(7,24))
    print('Area with stitched wedge:',improved,'; excess:',improved-F(7,24))
    print('Lower bound for the height ratio in a mixed return:',rank_ratio)


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    main()
