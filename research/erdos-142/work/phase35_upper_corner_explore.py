"""Fraction-only exploration of a kinked roof on the upper corner."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import isqrt

from phase35_corner_referee import read_cells, lin_integral, ROOT
from phase34_ridge_mass import model, L, DELTA, E
from phase30_ridge_polygon_referee import log_bounds
from phase9_three_lift_certificate import interiors_overlap
from torus_polygons import hull, area, add, scale, cut, restrict


A = (1 + L) / 2
X = A - F(1,2)
ETA = F(1,10**8)
ROOF = F(5738,10**6)
TAGS = ((0,0), (0,1), (1,0))


def disjoint_mod(p,q):
    for dx,dy in product((-1,0,1), repeat=2):
        if interiors_overlap(p,scale(q,1,(dx,dy))):
            return False
    return True


def cropped(d):
    base,zero=read_cells()
    # read_cells already cropped at 1/360 and skipped c0, whose booked area is zero.
    assert d>=F(1,360)
    affine=model(L,DELTA,E)[3]
    old=affine.copy()
    mass=sum(lin_integral(u-m,v-b,l,r) for l,r,m,b,u,v in base)
    for lo,r,t,v,m,b,g,p in zero:
        l=max(X+d,lo)
        if l>=r:
            continue
        # The cap's low boundary is concave. Local secants give guaranteed outer hulls.
        for j in range(4):
            s=l+(r-l)*F(j,4)
            e=l+(r-l)*F(j+1,4)
            old.append(hull([(x,t*x+v) for x in (s,e)]+
                            [(x,m*x+b-g/(x+p)) for x in (s,e)]))
        lowlog=log_bounds((r+p)/(l+p))[0]
        mass+=max(0,lin_integral(t-m,v-b,l,r)+g*lowlog)
    return old,mass


def triangle(d, roof):
    # In coordinates s=x-A, v=x+y-1-A use eta<v<s<d, s+v<roof.
    pp=hull([(A+ETA,1),(A+d,1),(A+d,1-d+ETA)])
    return restrict(pp, lambda w: roof-((w[0]-A)+(w[0]+w[1]-1-A)))


def verify(d,roof=ROOF):
    old,mass=cropped(d)
    pp=triangle(d,roof)
    for i,j in combinations_with_replacement(range(len(old)),2):
        if not disjoint_mod(pp,add(old[i],old[j])):
            return ('old sums',i,j)
    bad=cut(add(scale(pp,2),scale(pp,-1)),[(1,1,1+A)])
    for e in [pp,bad]:
        for i,j in TAGS:
            if not e: continue
            t=scale(e,F(1,2),(F(i,2),F(j,2)))
            for k,o in enumerate(old):
                if not disjoint_mod(t,o):
                    return ('old intersection' if e==pp else 'mixed',k,i,j)
    total=F(((mass+3*area(pp)/4)*10**15).__floor__(),10**15)
    coef=isqrt((4*10**26*log_bounds(1/total)[1]/log_bounds(F(2))[0]).__floor__())+1
    return 'pass',total,F(coef,10**13)


if __name__=='__main__':
    for d in [F(1,360),F(1,350),F(3,1000),F(1,300),F(1,250),F(1,220),
              F(1,200),F(57,10000)]:
        print('depth',d,'roof cap',ROOF,verify(d),flush=True)
