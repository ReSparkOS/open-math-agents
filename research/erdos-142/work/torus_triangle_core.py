"""Test triangle unions against finite torus midpoint cores, independent of height form."""
import argparse
import itertools
from collections import Counter
from functools import lru_cache

from torus_midpoint_core import midpoint_core
from torus_triangle_trade import shapes


def inside(shape,x,y,den):
    for a,b in zip(shape,shape[1:]+shape[:1]):
        if (b[0]-a[0])*(y-den*a[1]) <= (b[1]-a[1])*(x-den*a[0]):
            return False
    return True


@lru_cache(None)
def samples(m,mesh,shift):
    bycell=[set() for _ in range(4*m*m)]
    den=11*mesh
    dx,dy=shift
    for i,j,a,b in itertools.product(range(m),range(m),range(mesh),range(mesh)):
        x,y=2*(11*a+dx),2*(11*b+dy)
        for t,tri in enumerate(shapes):
            if inside(tri,x,y,den):
                bycell[4*(m*i+j)+t].add((i*mesh+a,j*mesh+b))
                break
    return bycell


def orbit(m,shape):
    for a,b,flip in itertools.product(range(m),range(m),(False,True)):
        moved=[]
        for n in shape:
            i,j,t=n//(4*m),n//4%m,n%4
            if flip: i,j,t=-1-i,-1-j,3-t
            moved.append(4*(m*((a+i)%m)+(b+j)%m)+t)
        yield tuple(sorted(moved))


def contains_core(m,shape,qs):
    for q in qs:
        for shift in [(1,2),(3,1),(7,8),(9,2)]:
            cells=samples(m,q,shift)
            pts=set().union(*(cells[n] for n in shape))
            core,_=midpoint_core(m*q,pts)
            if core: return q,shift
    return None


def classify(m,k,qs):
    seen=set()
    tally=Counter()
    remaining=[]
    for shape in itertools.combinations(range(4*m*m),k):
        if shape in seen: continue
        moves=set(orbit(m,shape))
        seen.update(moves)
        hit=contains_core(m,shape,qs)
        if hit:
            tally[hit[0]]+=len(moves)
        else:
            tally['undecided']+=len(moves)
            remaining.append(shape)
    return dict(tally),remaining


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mesh",type=int)
    p.add_argument("number",type=int)
    p.add_argument("samples",nargs="+",type=int)
    args=p.parse_args()
    tally,remaining=classify(args.mesh,args.number,args.samples)
    print(tally,"representatives without obstruction:",len(remaining))
    for s in remaining: print(s)
