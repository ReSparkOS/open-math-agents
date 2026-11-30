"""Exact sumset holes for the trimmed plateau and every zero-sheet width.

All subtraction is on rational convex polygons. Boundaries are immaterial
to area. The common core and envelope bracket *all* plateau cuts.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from torus_polygons import add, area, cut, rect, scale, subtract

EPS,ETA=F(1,10**6),F(1,60000)
CB,CT=F(5,4),F(31,24)
TOP=F(17,12)


def pieces(c):
    half=F(1,2)
    lower=cut(rect(half,1,0,1),[(1,1,F(2,3)),(-1,-1,-F(7,6))])
    strip=[(1,1,F(7,6)+EPS),(-1,-1,-c)]
    right=rect(half,1,0,half);left=rect(0,half,half,1)
    return [lower,cut(right,strip),cut(left,strip+[(2,1,F(3,2)+EPS)])]


def upper(lo):
    strip=[(1,1,lo),(-1,-1,-TOP)]
    return [cut(rect(F(1,2),1,0,F(1,2)),strip),cut(rect(0,F(1,2),F(1,2),1),strip)]


def holes(cells):
    rem=[rect()]
    for p,q in combinations_with_replacement(cells,2):
        obstacle=add(p,q)
        for shift in product((0,-1),repeat=2):
            reduced=scale(obstacle,1,shift)
            rem=[out for cell in rem for out in subtract(cell,reduced)]
    return rem


def certify(cells,smin):
    rem=holes(cells)
    smax=F(11,6)+EPS
    assert all(smin<=x+y<=smax for r in rem for x,y in r)
    actual=sum(map(area,rem),F(0))
    expected=area(cut(rect(),[(1,1,smin),(-1,-1,-smax)]))
    assert actual==expected
    return actual


def residual(A):
    margin=max(F(0),F(1,6)-A/2)
    width=min(EPS,margin)
    return margin*width-width*width/2


def square_radius(p):
    """Radius of a contained axis-parallel square at the vertex barycentre."""
    u,v=(sum(q[i] for q in p)/len(p) for i in (0,1))
    return min(((z-x)*(v-y)-(w-y)*(u-x))/(abs(z-x)+abs(w-y))
               for (x,y),(z,w) in zip(p,p[1:]+p[:1]))


def reassignment_coefficient(upper_cells,lower_cells):
    radii=list(map(square_radius,lower_cells))
    assert min(radii)>0
    return sum((area(add(upper_cells[i],upper_cells[j]))/min(radii[i],radii[j])
                for i,j in combinations_with_replacement(range(len(radii)),2)),F(0))


def verify():
    assert __debug__
    s=F(11,6)
    lower=pieces(CB)
    core=lower+upper(CT+ETA/2)
    envelope=[lower[0],*upper(F(7,6)+EPS)]
    common=EPS/6-EPS**2/2
    assert certify(core,s)==certify(envelope,s)==common
    assert certify(lower,F(3,2))==F(1,9)+common
    for c in (CB,F(61,48),CT):
        assert certify(pieces(c),2*c-1)==area(cut(rect(),[(1,1,2*c-1),(-1,-1,-s-EPS)]))
        assert certify(pieces(c)+upper(c+ETA/2),s)==common
    assert residual(F(0))==common
    assert residual(F(25,108))==F(2749973,54000000000000)
    assert residual(F(121,400))==F(92497,6000000000000)
    assert residual(F(1,3))==0
    scaffold=reassignment_coefficient(core,core)
    old=reassignment_coefficient(pieces(CT),lower)
    assert scaffold==F(5408681427160867,51132340950000) and 2*scaffold**2<150**2
    assert old==F(2252828500009,34090500000) and 2*old**2<94**2
    print('Common plateau core, envelope and three cuts have the same uncovered strip:',common)
    print('Hole with seven/eight zero sheet:',residual(F(121,400)),
          'full limiting sheet:',residual(F(1,3)))
    for c in (CB,CT):
        L=3-2*c
        bound=L*ETA-ETA**2/2+EPS/6-EPS**2/2
        print('Outside-strip area ceiling, cut',c,':',bound)
    print('Squared reassignment estimates: coefficient < 150 for five cells, < 94 for old cells.')


if __name__=='__main__':
    verify()
