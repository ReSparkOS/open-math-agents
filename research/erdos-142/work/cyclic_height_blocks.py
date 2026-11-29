"""Construct finite cyclic height blocks and independently check integer certificates.

Start with a rational sample of the published torus polygons, try adjoining
residues if the exact midpoint-peeling test permits it, then ask a linear
program for small heights. All reported witnesses are rechecked using only
ordinary integer operations. A finite witness gives no uniform asymptotic.
"""
import argparse
import json
import math
import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def bits(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask-=low


def feasible(s,m):
    full=(1<<m)-1
    neg=sum(1<<(-v%m) for v in bits(s))
    while s:
        drop=0
        for y in bits(s):
            shift=2*y%m
            reflected=((neg<<shift)&full)|(neg>>(m-shift))
            if (s&reflected).bit_count()==1:
                drop|=1<<y
        if not drop: return False
        s-=drop
        for y in bits(drop): neg-=1<<(-y%m)
    return True


def seed(p,q,eps):
    m=p*q
    chosen=[]
    for v in range(m):
        a,b=Fraction(v%p,p),Fraction(v%q,q)
        s=a+b
        if ((2*a>=1 and Fraction(2,3)<s<=Fraction(7,6)) or
                (2*a>=1 and 2*b<1 and Fraction(7,6)+eps<=s<=Fraction(17,12)) or
                (2*a<1 and 2*b>=1 and Fraction(7,6)+eps<=s<=Fraction(17,12)
                 and a+s>=Fraction(3,2)+eps)):
            chosen.append(v)
    return sum(1<<v for v in chosen)


def compress(m,S):
    index={x:i for i,x in enumerate(S)}
    ap=[(index[x],index[y],index[z]) for y in S for x in S
        if x<(z:=(2*y-x)%m) and z in index]
    row=[]; col=[]; val=[]
    for j,(a,b,c) in enumerate(ap):
        row.extend([j]*3); col.extend([a,b,c]); val.extend([-1,2,-1])
    for j in range(len(S)):
        row.extend([len(ap)+j]*2); col.extend([j,len(S)]); val.extend([1,-1])
    mat=coo_matrix((val,(row,col)),shape=(len(ap)+len(S),len(S)+1)).tocsr()
    rhs=np.r_[np.full(len(ap),-1.),np.zeros(len(S))]
    result=linprog(np.r_[np.zeros(len(S)),1.],A_ub=mat,b_ub=rhs,bounds=(0,None),method="highs")
    if not result.success:
        return None
    heights=result.x[:-1]
    for factor in (1,1.1,1.25,1.5,2,3):
        h=[round(factor*x) for x in heights]
        if all(h[a]+h[c]>=2*h[b]+1 for a,b,c in ap):
            return h
    return None


def verify(data):
    m=data["modulus"]
    S=data["residues"]; h=data["heights"]
    assert len(S)==len(h)==len(set(S)) and min(S)>=0 and max(S)<m
    heights=dict(zip(S,h))
    assert all(isinstance(x,int) and x>=0 for x in h) and max(h)==data["height_cap"]
    for x in S:
        for y in S:
            z=(2*y-x)%m
            if z in heights:
                gap=heights[x]+heights[z]-2*heights[y]
                assert gap>=0 and (x==z or gap>0)


def build(p,q,rounds,rng):
    assert math.gcd(p,q)==1 and p%2 and q%2
    m=p*q
    start=seed(p,q,Fraction(1,100))
    assert feasible(start,m)
    best=None
    for round_no in range(rounds):
        s=start
        if round_no:
            for i in bits(start):
                if rng.random()<.035: s &= ~(1<<i)
        order=list(range(m)); rng.shuffle(order)
        for i in order:
            if not s>>i&1 and feasible(s | 1<<i,m): s |= 1<<i
        S=list(bits(s))
        h=compress(m,S)
        if h is None: continue
        record={"modulus":m,"factors":[p,q],"seed_size":start.bit_count(),
                "height_cap":max(h),"residues":S,"heights":h}
        verify(record)
        # Seek a large set at comparable total height. Keep height growth
        # visible alongside the density in the reported certificate.
        if best is None or (len(S),-max(h))>(len(best["residues"]),-best["height_cap"]):
            best=record
    if best is None: raise RuntimeError("no checked height produced")
    return best


def shifted_seed(p,q,resolution):
    """Sample the limiting polygons at translated grids; compare exact areas by counting."""
    m=p*q
    denominator=m*resolution
    best=[]
    best_shift=(0,0)
    for i in range(resolution):
        for j in range(resolution):
            points=[]
            for x in range(m):
                a=(resolution*(x%p)+i)*q
                b=(resolution*(x%q)+j)*p
                s=a+b
                if ((2*a>=denominator and 4*denominator<6*s<=7*denominator)
                    or (14*denominator<12*s<=17*denominator and
                        ((2*a>=denominator and 2*b<denominator) or
                         (2*a<denominator and 2*b>=denominator and 2*(a+s)>3*denominator)))):
                    points.append(x)
            if len(points)>len(best):
                best,best_shift=points,(i,j)
    return best,best_shift


def fixed_budget(p,q,rounds,rng,multiple,resolution=0):
    assert math.gcd(p,q)==1 and p%2 and q%2
    m=p*q
    cap=multiple*m
    if resolution:
        initial,shift=shifted_seed(p,q,resolution)
    else:
        initial=list(bits(seed(p,q,Fraction(1,100))))
    initial_heights=compress(m,initial)
    if initial_heights is None:
        raise RuntimeError("failed to compress the original seed")
    best={}
    for run in range(rounds):
        heights={a:b for a,b in zip(initial,initial_heights) if b<=cap}
        if run and best:
            heights={a:b for a,b in best.items() if rng.random()>.025}
        for sweep in range(3):
            order=list(set(range(m))-heights.keys()); rng.shuffle(order)
            for x in order:
                lo,hi=0,cap
                for y,hy in heights.items():
                    other=heights.get((2*y-x)%m)
                    if other is not None:
                        lo=max(lo,2*hy-other+1)
                    other=heights.get((2*x-y)%m)
                    if other is not None:
                        hi=min(hi,(hy+other-1)//2)
                    if lo>hi: break
                if lo<=hi:
                    heights[x]=(lo if run%2==0 else (3*lo+hi)//4)
            S=sorted(heights)
            compressed=compress(m,S)
            if compressed is not None and max(compressed)<=max(heights.values()):
                heights=dict(zip(S,compressed))
        if (len(heights),-max(heights.values()))>(len(best),-max(best.values(),default=0)):
            best=heights
    S=sorted(best)
    data={"modulus":m,"factors":[p,q],"seed_size":len(initial),"budget_multiple":multiple,
          "height_cap":max(best.values()),"residues":S,"heights":[best[x] for x in S]}
    if resolution:
        data["grid_resolution"]=resolution
        data["grid_shift_numerators"]=shift
    verify(data)
    return data


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("p",type=int);p.add_argument("q",type=int)
    p.add_argument("--rounds",type=int,default=4)
    p.add_argument("--seed",type=int,default=142)
    p.add_argument("--budget-multiple",type=int)
    p.add_argument("--grid-resolution",type=int,default=0)
    args=p.parse_args()
    rng=random.Random(args.seed)
    data=(build(args.p,args.q,args.rounds,rng) if args.budget_multiple is None else
          fixed_budget(args.p,args.q,args.rounds,rng,args.budget_multiple,args.grid_resolution))
    print(json.dumps(data),flush=True)
