"""Exact polygon and mixed-row certificate for the cutoff 5/4 and slope 7/25."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

from phase9_three_lift_certificate import area, hull, interiors_overlap, polygon


L, N, C = F(1,2), F(1,3), F(9,16)
SLOPE, ETA, EPS = F(7,25), F(1,60000), F(1,10**6)
TAGS = ((1,0),(0,1),(0,0))


def build_cells():
    unit = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]
    old = [
        [(1,0,F(1,2)),(1,1,F(2,3)),(-1,-1,F(-7,6))],
        [(1,0,F(1,2)),(0,-1,F(-1,2)),(1,1,F(7,6)+EPS)],
        [(-1,0,F(-1,2)),(0,1,F(1,2)),(1,1,F(7,6)+EPS),(2,1,F(3,2)+EPS)]]
    polys = [polygon(unit+facets+[(-1,-1,F(-5,4))]) for facets in old]
    bases = []
    for i,j in TAGS:
        strip = [(1,1,F(3,2)+ETA),(-1,-1,-F(11,6))]
        if i+j==0:
            strip += [(-1,0,F(-99,100)),(1-SLOPE,1,F(11,6)-SLOPE)]
        base = polygon(unit+strip)
        bases.append(base)
        polys.append([((x+i)/2,(y+j)/2) for x,y in base])
    return polys,bases


def verify():
    assert __debug__
    cells,bases = build_cells()
    assert all(not interiors_overlap(x,y) for x,y in combinations(cells,2))
    counts = [0,0,0,0]
    for i,j in combinations_with_replacement(range(6),2):
        sums = hull((x+s,y+t) for x,y in cells[i] for s,t in cells[j])
        for m in range(3):
            for h,k in product((-1,0,1), repeat=2):
                target = [(2*x+h,2*y+k) for x,y in cells[3+m]]
                if not interiors_overlap(sums,target):
                    continue
                assert j>=3
                if i>=3:
                    assert TAGS[i-3]==TAGS[j-3]==(TAGS[m][0]+h,TAGS[m][1]+k)
                    counts[3]+=1
                else:
                    ex,ey=TAGS[j-3]
                    wrap=(TAGS[m][0]+h,TAGS[m][1]+k)
                    if ex+ey==0:
                        assert wrap==(0,0) and i==0
                        counts[2]+=1
                    else:
                        assert wrap==(ex,ey)
                        # For an upper old point, both coordinate cover conditions
                        # hold. In tag (1,0) the point must be in the right polygon.
                        if i:
                            assert (ex,ey)==((1,0) if i==1 else (0,1))
                        counts[int(i!=0)]+=1
    assert min(counts)>0
    # Write s=n_r, and let E=n_q(C-a_r)-s(C-a_q).
    # For an upper old point E > s(C-L), hence f_q/f_r > 1+(C-L)/C.
    # For a lower old point E > 2s²−(13/48)s+1/96 >= 23/18432.
    low_min = F(1,96) - F(13,48)**2/8
    assert low_min == F(23,18432)
    low_margin = low_min/(N*C)
    # For a zero-bit endpoint the improvement above 1 is at least
    # (1/2-C*SLOPE/N)*a_q/C, since a_q>1/100.
    even_margin=(F(1,2)-C*SLOPE/N)/(100*C)
    delta = min((C-L)/C,low_margin,even_margin)
    assert delta > 0
    exponent=10000
    # Avoid large integer powers by a rational lower binomial truncation.
    from math import comb
    assert (C-L)/C*sum(comb(exponent,i)*delta**i for i in range(7))>F(5,2)
    theta=sum(map(area,cells))
    assert theta>F(22358868192889,76500000000000)>F(7,24)
    print('polygon areas', *map(area,cells))
    print('low odd, high odd, zero-bit, all-new returns',counts)
    print('uniform excess in f ratio:',delta,'power:',exponent)
    print('area',theta,'surplus',theta-F(7,24))
    with localcontext() as ctx:
        ctx.prec=35
        print('base-2 coefficient',2*((Decimal(theta.denominator)/Decimal(theta.numerator)).ln()/Decimal(2).ln()).sqrt())


if __name__=='__main__':
    verify()
