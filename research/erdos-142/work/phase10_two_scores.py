"""Exact certificate for a seventh polygon and a maximum of two convex heights."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

from phase9_refined_three_lift import build_cells, C, ETA, L, N, SLOPE
from phase9_three_lift_certificate import area, hull, interiors_overlap, polygon


T = F(1,50)
DELTA = F(11,22500)
POWER = 10000
TAGS = ((1,0),(0,1),(0,0),(0,0))


def seven_cells():
    cells,_ = build_cells()
    # (a,b) coordinates. The last inequality leaves out the earlier zero-bit patch.
    facet_rows = [(1,0,F(9,50)),(-1,0,F(-121,400)),(0,1,0),
                  (F(-1,5),-1,F(-143,2000)),(F(-2,5),-1,F(-121,1000)),
                  (-1,-1,ETA-L),(1,1,L-N),(1-SLOPE,1,L-N)]
    ab = polygon(facet_rows)
    new = hull(((1-a)/2,(1-b)/2) for a,b in ab)
    return cells+[new],ab


def quadratic_minimum(fn):
    c = fn(F(0))
    b = (fn(F(1))-fn(F(-1)))/2
    a = (fn(F(1))+fn(F(-1)))/2-c
    assert a>0
    return c-b*b/(4*a)


def score_bounds():
    # An old zero-bit endpoint has a<25/108, so a_r<a/2<25/216.
    limit=(L-N)/(1-SLOPE)/2
    assert limit==F(25,216)
    assert all(7*T*(C-a)<T+L-N-a for a in (0,limit))
    # High old partner: f2(q)/f2(r)>2(b_r+T)/(2b_r+T).
    # Low old partner: n_q>4n_r, f1(q)>=n_q/C, f2(r)<=7n_r.
    assert min(T/(2*L+T),4/(7*C)-1)>DELTA
    # Upper bounds for b enforce both comparisons on the added patch.
    def first(a):
        b=F(143,2000)-a/5
        return 7*T*(L-a-b)*(C-a/2)-(1+DELTA)*N*(T+b)
    def second(a):
        b=F(121,1000)-2*a/5
        return (L-a-b)*(T+L-N-a/2)-(1+DELTA)*N*(T+b)
    minima=quadratic_minimum(first),quadratic_minimum(second)
    assert min(minima)>0
    assert T/C*sum(comb(POWER,i)*DELTA**i for i in range(14))>F(5,2)
    return minima


def branch_checks(cells):
    hits = [0,0,0,0,0]
    tested = 0
    for i,j in combinations_with_replacement(range(7),2):
        sums = hull((x+s,y+t) for x,y in cells[i] for s,t in cells[j])
        for m in range(7):
            for u,v in product((-1,0,1),repeat=2):
                tested += 1
                if m<3:
                    continue  # Old middles are already covered by the constant offset.
                target = [(2*x+u,2*y+v) for x,y in cells[m]]
                if not interiors_overlap(sums,target):
                    continue
                assert j>=3
                wrap=(TAGS[m-3][0]+u,TAGS[m-3][1]+v)
                if i>=3:
                    assert TAGS[i-3]==TAGS[j-3]==wrap
                    hits[4]+=1
                elif j in (3,4):
                    assert wrap==TAGS[j-3]
                    if i:
                        assert wrap==((1,0) if i==1 else (0,1))
                    hits[int(i!=0)]+=1
                else:
                    assert i==0 and wrap==(0,0)
                    hits[2+int(j==6)]+=1
    assert tested==1764 and min(hits)>0
    return hits


def verify():
    assert __debug__
    cells,ab=seven_cells()
    assert all(not interiors_overlap(p,r) for p,r in combinations(cells,2))
    assert all(area(p)>0 for p in cells)
    theta=sum(map(area,cells))
    assert theta-F(11866853377853,40500000000000)==area(ab)/4
    print('Added polygon in (a,b):',[(str(a),str(b)) for a,b in ab])
    print('Mixed and all-new nonempty carry counts:',branch_checks(cells))
    print('Rational lower bounds for the two edge margins:',score_bounds())
    print('Added area:',area(ab)/4,'total:',theta)
    with localcontext() as ctx:
        ctx.prec=40
        d=Decimal(theta.numerator)/Decimal(theta.denominator)
        print('Area and base-2 coefficient:',d,2*((-d.ln())/Decimal(2).ln()).sqrt())


if __name__=='__main__':
    verify()
