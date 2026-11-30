"""Exact independent geometry tests for a new top layer on the cropped retuned ridge."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from phase34_ridge_mass import model, L, DELTA, E
from phase9_three_lift_certificate import hull, interiors_overlap, area
from torus_polygons import scale, add, cut

H=(3*L-1)/2
A=1-L+H
X=A-Q(1,2)
D=Q(1,360)
ETA=Q(1,10**8)
TAGS=((0,0),(0,1),(1,0))


def no_overlap(p, q):
    for dx,dy in product((-1,0,1),repeat=2):
        if interiors_overlap(p,scale(q,1,(dx,dy))):
            return False
    return True


def data(d=D, eta=ETA):
    _,_,_,base=model(L,DELTA,E)
    # Use a lower linear bound on the zero-tag sum supplied by UpperCornerFrame.zero_level_min.
    zero=[cut(scale(p,1,(-Q(1,2),0)),[(1,0,X+d)]) for p in base[3:5]]
    old=base+[p for p in zero if p]
    tri=hull([(A+eta,1),(A+d,1),(A+d,1-d+eta)])
    return old,tri


def validate(d=D,eta=ETA):
    old,tri = data(d,eta)
    old=old[:7]+[cut(p,[(1,1,Q(18,25))]) for p in old[7:]]
    for p,q in combinations_with_replacement(old,2):
        assert no_overlap(tri,add(p,q)), ('old sum', d)
    for p in old:
        for i,j in TAGS:
            assert no_overlap(scale(tri,Q(1,2),(Q(i,2),Q(j,2))),p)
    diff=add(scale(tri,2),scale(tri,-1))
    # If v(2w_mid-w_end)>0 then the old partner belongs to this polygon's lift.
    forbidden=cut(diff,[(1,1,1+A)])
    for i,j in TAGS:
        lifted=scale(forbidden,Q(1,2),(Q(i,2),Q(j,2)))
        for p in old:
            assert no_overlap(lifted,p),('mixed return',i,j,p)
    return tri


if __name__=='__main__':
    tri=validate()
    print('ridge corner A, cut D, trim:',A,D,ETA)
    print('three-tag area',3*area(tri)/4,float(3*area(tri)/4))

