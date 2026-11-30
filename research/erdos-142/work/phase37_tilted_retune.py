"""Exact outer-cell checks and area of position-dependent seam tags at variable parameters."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import isqrt
from phase37_seams_bottom import outer_sites, L, A, R
from phase36_joint_ridge import ETA
from phase9_three_lift_certificate import interiors_overlap
from phase30_ridge_polygon_referee import log_bounds
from torus_polygons import rect,cut,scale,add,area

HALF=F(1,2)
SITES=outer_sites()
TAGS=((0,0),(1,1),(0,1))
floor3=F('0.2971430496001119')

def geometry(b,c,t,a=HALF,slanted=False):
    roi=cut(rect(a,b,ETA,1),[(-2,-1,-2*b),(t,-1,t*(2*c-1))])
    assert roi and 0<min(y for x,y in roi)<max(y for x,y in roi)<F(1,2)
    forms=[roi,roi,cut(roi,[(1,F(1,2) if slanted else 0,2*b-1)])]
    return roi,forms

def test(b,c,t,a=HALF,slanted=False):
    roi,forms=geometry(b,c,t,a,slanted)
    old=[cut(q,[(-t,1,-t*c)]) for q in SITES]
    moved_old=[scale(q,1,k) for q in old if q for k in product((-1,0,1),repeat=2)]
    for i,p in enumerate(old):
        for j in range(i,len(old)):
            if not p or not old[j]:continue
            q=add(p,old[j])
            for shift in product((0,-1),repeat=2):
                if interiors_overlap(roi,scale(q,1,shift)):
                    return 'old+old',i,j,shift
    for (i,j),end in zip(TAGS,forms):
        p=scale(end,HALF,(HALF*i,HALF*j))
        # For a mixed row to violate rank, 2m_y-e_y must be positive.
        q=cut(add(scale(roi,2),scale(end,-1)),[(0,1,0)])
        bad=scale(q,HALF,(HALF*i,HALF*j))
        for ii,ps in enumerate(moved_old):
            if interiors_overlap(p,ps):return 'physical intersection',i,j,ii
            if interiors_overlap(bad,ps):return 'mixed',i,j,ii
    return 'pass',

def mass(b,c,t,a=HALF,slanted=False):
    _,forms=geometry(b,c,t,a,slanted)
    new=sum(map(area,forms),F(0))/4
    cost=t*(1-c)**2/2
    base=floor3+new-cost
    return base,new,cost

def bracket(base):
    floor=F((base*10**16).__floor__(),10**16)
    c=isqrt((4*10**32*log_bounds(1/floor)[1]/log_bounds(F(2))[0]).__floor__())+1
    return floor,F(c,10**16)

if __name__=='__main__':
    import argparse
    par=argparse.ArgumentParser()
    par.add_argument('values',nargs='*',type=F)
    par.add_argument('--slanted',action='store_true')
    args=par.parse_args()
    if args.values:
        b,c,t=args.values
        print(b,c,t,bracket(mass(b,c,t,slanted=args.slanted)[0]),test(b,c,t,slanted=args.slanted),flush=True)
    else:
        for t in [F(i,100) for i in (4,5,6,8,10,12,14,16,18,20,25,30,40)]:
            b,c=F(79,100),F(129,200)
            print('slope',t,'area',float(mass(b,c,t)[0]),test(b,c,t),flush=True)
