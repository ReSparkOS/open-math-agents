"""Exact polygon, score and modular branch certificate for the eighth triangle."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

from phase10_two_scores import DELTA, TAGS, seven_cells
from phase9_three_lift_certificate import area, hull, interiors_overlap, polygon


def verify():
    assert __debug__
    L,h,C,t = F(1,2),F(1,3),F(9,16),F(1,50)
    slope,intercept = F(19,50), F(509,1500)
    # n=L-a-b. The last two rows separate the two previous zero-tag polygons.
    tri = polygon([(slope-1,-1,intercept-L), (F(18,25),1,F(1,6)),
                   (F(1,5),1,F(143,2000))])
    assert tri==[(F(3,50),F(463,3750)),(F(571,3120),F(1361,39000)),
                 (F(107,504),F(3659,126000))]
    assert all(0<a<F(1,4) and b>0 and F(1,60000)<L-a-b<h for a,b in tri)
    smaller=polygon([(1,0,F(1,10)),(-1,0,-F(9,50)),
                     (F(18,25),1,F(1,6)),(F(8,25)-1,-1,h-L)])
    assert all(slope*a-b-a>=intercept-L and a/5+b>=F(143,2000) for a,b in smaller)
    assert area(smaller)/4==F(7,62500)
    cells,_=seven_cells()
    tags=[*TAGS,(0,0)]
    cells=cells+[hull(((1-a)/2,(1-b)/2) for a,b in tri)]
    assert all(not interiors_overlap(f,g) for f,g in combinations(cells,2))
    theta=sum(map(area,cells))
    assert area(cells[-1])==F(3682561,15724800000)
    assert theta==F(6937277575883,23625000000000)

    # The global minimum of the endpoint's first-score cross product.
    def gap(a):
        a=F(a)
        return (intercept-slope*a)*(C-a/2)-(1+DELTA)*h*(C-a)
    lead=(gap(1)+gap(-1))/2-gap(0)
    linear=(gap(1)-gap(-1))/2
    minimizer=-linear/(2*lead)
    assert (lead,minimizer,gap(minimizer)) == (F(19,100),F(26957,205200),
                                              F(959351,221616000000))
    # Here the middle parameter A is <= a/2 <= 1/8, and its level is <= h.
    assert min(t+L-h-A-7*t*(C-A) for A in (0,F(1,8)))==F(1,2400)
    # All prefactors in the middle are at most twice the new endpoint's first.
    assert max(C,t+L)/2<=C-F(1,4)
    assert 1+10000*DELTA>=5

    # Exhaustively inspect every modular return branch in physical coordinates.
    hits=[0]*4
    for i,j in combinations_with_replacement(range(8),2):
        sums=hull((x+s,y+t) for x,y in cells[i] for s,t in cells[j])
        for m in range(3,8):
            for dx,dy in product((-1,0,1),repeat=2):
                target=[(2*x+dx,2*y+dy) for x,y in cells[m]]
                if not interiors_overlap(sums,target):continue
                assert j>=3
                wrap=tags[m-3][0]+dx,tags[m-3][1]+dy
                if i>=3:
                    assert tags[i-3]==tags[j-3]==wrap
                    hits[3]+=1
                elif j in (3,4):
                    assert wrap==tags[j-3]
                    if i:assert wrap==((1,0) if i==1 else (0,1))
                    hits[int(i!=0)]+=1
                else:
                    assert i==0 and wrap==(0,0)
                    hits[2]+=1
    assert min(hits)>0
    with localcontext() as ctx:
        ctx.prec=32
        d=Decimal(theta.numerator)/Decimal(theta.denominator)
        coefficient=2*((-d.ln())/Decimal(2).ln()).sqrt()
        print("area increase",area(cells[-1]),"total",theta,"coefficient",coefficient)
    print("mixed odd lower, odd upper, even lower; all-new branch counts",hits)


if __name__=="__main__":
    verify()
