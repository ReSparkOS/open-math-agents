"""Find closed midpoint configurations on translates of the full flat tile.
Floating point is used only to discover candidate sets quickly; each retained
center is independently matched with two distinct physical endpoints exactly.
"""
import argparse
import json
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
import numpy as np
from phase29_torus_cover import EPS, XI, DELTA, START, target_box, membership

def exact_rows(active, m):
    """Check every midpoint using actual pairs; no convolution arithmetic here."""
    support = set(map(int,active))
    if 0 not in support:
        return False
    residues = {v:divmod(v,m) for v in support}
    # Different half-period cousins have exactly the same legal pairs.
    needed = {(2*i % m,2*j % m) for i,j in residues.values()}
    for i,j in needed:
        for v,(x,y) in residues.items():
            w = ((i-x)%m)*m+(j-y)%m
            if w != v and w in support:
                break
        else:
            return False
    return True

def core(mask,m,double):
    active=mask.reshape(m,m).copy()
    while active[0,0]:
        active_points=np.flatnonzero(active)
        sums=np.rint(np.fft.irfft2(np.fft.rfft2(active)**2,s=(m,m))).astype(np.int64).ravel()
        sums-=np.bincount(double[active_points],minlength=m*m)
        keep=(sums[double]>0).reshape(m,m)&active
        if np.array_equal(keep,active):
            return exact_rows(active_points,m)
        active=keep
    return False

def zero_vectors(size,m,i,j):
    # Evaluate all zero-tag support facets at the exact lower base corner.
    d=lcm(24,2*size,m,67,10**9)
    if d>2**55: raise OverflowError("scale outside the exact int64 range")
    def scaled(f):
        f=F(f)*d
        assert f.denominator==1
        return f.numerator
    vals=np.arange(m,dtype=np.int64)*scaled(F(1,m))
    step=scaled(F(1,size)); e=scaled(EPS)
    x=scaled((1-F(i,size))/2)+vals[:,None]
    y=scaled((F(5,12)+F(i+j,size))/2)+vals[None,:]
    dx=x%d; dy=y%d
    # x decreases by step/2; y increases by step as the two base variables move.
    fixed=(dx-step//2>0)&(dy>0)&(dy+step<d)
    a0=d-2*dx
    n0=2*(dx+dy)-scaled(F(17,12))
    a1=a0+step; n1=n0+step
    allowed=(fixed&(a0>0)&(a1<d//2)&(n0>e)&(n1<scaled(F(3,8)))&
             (a1+n1<scaled(F(7,12)))&
             ((n1<d//4)|(a0>n1+scaled(START-F(1,4)))))
    ii,jj=np.nonzero(allowed)
    out=np.zeros((m,m),dtype=np.bool_)
    if len(ii):
        # The minimum of upper bounds for the three pieces is an upper bound
        # for twice the roof on the entire interval. Products use Python integers.
        lo=a0[ii,0].astype(object); hi=a1[ii,0].astype(object)
        bottom=n0[ii,jj].astype(object)
        L=scaled(F(7,12)); C=L-e
        twice_roof=np.minimum(2*L-lo,np.minimum(scaled(F(3,4)),
            np.maximum(d//2,d//2+hi-2*scaled(START))))
        out[ii,jj]=(d+e)*twice_roof*(C-lo)<d*bottom*(2*C-hi)
    return out.ravel()

def run(size,orders,output):
    boxes=[(i,j) for i in range(size//2) for j in range((3*size+7)//8) if target_box(size,i,j)]
    covered={}
    for m in orders:
        slots=np.arange(m*m)
        double=(2*(slots//m)%m)*m+(2*(slots%m)%m)
        verts={}
        for i,j in boxes:
            if (i,j) in covered:
                continue
            corners=[]
            for u,v in product(range(2),repeat=2):
                loc=i+u,j+v
                if loc not in verts:
                    verts[loc]=membership(size,m,*loc)
                corners.append(verts[loc])
            bits=reduce(np.bitwise_and,(t[0] for t in corners))
            same=reduce(np.bitwise_and,(t[1]==corners[0][1] for t in corners[1:]))
            mask=((bits!=0)&same)|zero_vectors(size,m,i,j)
            if mask[0]:
                continue
            mask[0]=True
            if core(mask,m,double):
                covered[i,j]=m
        print("order",m,"certified boxes",len(covered),"physical area",F(len(covered),4*size**2),flush=True)
        data={"size":size,"orders":orders,"use_zero":True,
              "boxes":[[i,j,m] for (i,j),m in sorted(covered.items())]}
        Path(output).write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")
    return covered

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size",type=int,default=96)
    parser.add_argument("--orders",type=int,nargs="+",default=[3,5,7,8,11,13,17,19,23,29,31])
    parser.add_argument("--output",required=True)
    a=parser.parse_args();run(a.size,a.orders,a.output)

