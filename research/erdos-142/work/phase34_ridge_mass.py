"""Positive-trim ridge mass from four polynomial bounds on the reciprocal floor."""
from fractions import Fraction as Q
from math import isqrt
from phase9_three_lift_certificate import polygon, area, interiors_overlap
from phase30_ridge_polygon_referee import log_bounds

HALF = Q(1, 2)
L, DELTA, E = Q(371, 639), Q(18, 391), Q(1, 10**12)


def model(L, delta, e):
    # Admissibility of this entire parameter box is RidgeTile.Data.admissible_scorePatch.
    assert Q(29,50) <= L <= Q(7,12) and Q(11,250) <= delta <= Q(47,1000)
    assert 0 < e <= Q(1, 10**8)
    A, B, cap = L, L+HALF, (3-L)/2
    h, H, C, T = 3*L-Q(3,2), (3*L-1)/2, L-e, L-HALF+2*e-delta
    # P and the two odd lift tags, in physical x,y coordinates.
    walls = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-cap)]
    polys = [polygon(walls+others) for others in (
        [(1,0,HALF),(1,1,A),(-1,-1,-B),(2,1,HALF+L+delta)],
        [(1,0,HALF),(0,-1,2*e-HALF),(1,1,B+e)],
        [(-1,0,-HALF),(0,1,HALF),(1,1,B+e),(2,1,3*HALF-e)])]
    strip = [(1,0,0),(-1,0,-HALF),(0,1,e),(0,-1,-H),(-1,-1,-L)]
    for i,j in ((1,0),(0,1)):
        for more in [[(0,-1,-h)],[(0,1,h),(1,-1,T-h)]]:
            P = polygon(strip+more)
            polys.append([((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(P)])
    assert all(not interiors_overlap(p,q) for i,p in enumerate(polys) for q in polys[:i])
    base = sum(area(p) for p in polys)
    # Zero sheet has both physical coordinates <1/2, unlike all seven base pieces.
    for p in polys:
        assert all(x >= HALF for x,y in p) or all(y >= HALF for x,y in p)
    top = [(Q(0),T,Q(0),h),(T,T+H-h,Q(1),h-T),
           (T+H-h,L-H,Q(0),H),(L-H,HALF,Q(-1),L)]
    assert all(0 <= x < y <= HALF for x,y,_,_ in top)
    assert all(top[i][1] == top[i+1][0] for i in range(3))
    return base, top, C, polys


def calculate(L=L, delta=DELTA, e=E, degree=20):
    base, top, C, polygons = model(L,delta,e)
    cap = sum((r-l)*(m*(r+l)/2+v) for l,r,m,v in top)
    lower_floor = upper_floor = Q(0)
    bills = []
    for x,y,s,v in top:
        l,r,m=2*x,min(2*y,HALF),s/2
        if l>=r: continue
        # (ma+v)(C-a)/(C-a/2) = 2(ma+v)+2Cm-2C(v+2Cm)/(2C-a).
        w = 2*C*(v+2*C*m)
        assert w >= 0
        z=(r-l)/(2*C-l)
        assert 0 < z < 1
        partial=sum(z**j/j for j in range(1,degree+1))
        tail=z**(degree+1)/((degree+1)*(1-z))
        poly=(r-l)*(m*(r+l)+2*v+2*C*m)
        upper_floor += poly-w*partial
        lower_floor += poly-w*(partial+tail)
        bills.append((l,r,z))
    # The zero sheet area is integral of (roof-max(e,floor))_+/4.
    # Integrating roof-floor-e pointwise is a lower bound even at degenerate tips.
    mass=base+(cap-(1+e)*upper_floor-HALF*e)/4
    # No area upper is claimed from this signed linear integral without clipping.
    return mass,base,cap,upper_floor-lower_floor,bills,polygons


def main():
    for label,p in [('published parameters',(Q(18,31),Q(23,500),Q(1,10**9))),
                    ('retuned parameters',(L,DELTA,E))]:
        mass,base,cap,error,bills,polygons=calculate(*p)
        unit=10**13
        mass_floor=Q((mass*unit).__floor__(),unit)
        # log_bounds takes argument >1 and uses an exact ratio series with its positive tail.
        hi=log_bounds(1/mass_floor)[1]; lo2=log_bounds(Q(2))[0]
        cnum=isqrt((4*unit**2*hi/lo2).__floor__())+1
        print(label,'L, displacement, trim:',*p)
        print('base area:',base,'; integral of roof:',cap)
        print('four reciprocal arguments:',[(z.numerator,z.denominator) for _,_,z in bills])
        print('floor-integral reciprocal truncation error <',Q((error*10**23).__ceil__(),10**23))
        print('certified mass >',int(mass_floor*unit),'/',unit)
        print('certified coefficient <',cnum,'/',unit)
    assert mass_floor > Q('0.29713490539')
    assert Q(cnum,unit) < Q('2.646363544')


if __name__ == '__main__':
    main()
