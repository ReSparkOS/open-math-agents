"""Certify rectangles of forbidden zero insertions by translated torsion subgroups.

Each vertex of a box uses exact integer half-plane tests, with a common carry and
a common convex piece required for all four vertices. The surviving midpoint
relations then work everywhere in its interior. No floating point is used.
"""
import argparse
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import lcm
import numpy as np

EPS = F(1,10**9)
DELTA = F(3,67)
XI = 2*EPS
START = F(1,12)+XI-DELTA
HALF = F(1,2)

def membership(size, order, ai, ni):
    # Coordinates live in the torus through q=((1-a)/2,(5/12+a+n)/2).
    # All thresholds and translated physical and base coordinates are exact.
    d = lcm(24,2*size,order,67,10**9)
    def c(t):
        x = F(t)*d
        assert x.denominator==1
        return x.numerator
    r = np.arange(order,dtype=np.int64)*c(F(1,order))
    x = c((1-F(ai,size))/2)+r[:,None]
    y = c((F(5,12)+F(ai+ni,size))/2)+r[None,:]
    carry = ((x//d)*2+(y//d)).astype(np.uint8)
    x,y = x%d,y%d
    s = x+y
    e = c(EPS)
    box = (x>0)&(x<d)&(y>0)&(y<d)
    old = box & (s<c(F(29,24)))
    lowold = old & (x>d//2)&(s>c(F(7,12)))&(s<c(F(13,12)))&(x+s>c(F(1,2)+F(7,12)+DELTA))
    upperold = old & (x>d//2)&(y<c(HALF-XI))&(s>c(F(13,12)+EPS))
    leftold = old & (x<d//2)&(y>d//2)&(s>c(F(13,12)+EPS))&(x+s>c(F(3,2)+EPS-XI))
    masks = lowold.astype(np.uint8)+2*upperold+4*leftold
    for index,(i,j) in enumerate(((1,0),(0,1))):
        w1,w2 = 2*x-i*d,2*y-j*d
        a,n = d-w1,w1+w2-c(F(17,12))
        in_box = (w1>0)&(w1<d)&(w2>0)&(w2<d)&(n>e)&(n<c(F(3,8)))&(a<d//2)
        low = in_box & (n<d//4)
        high = in_box & (a>n+c(START-F(1,4)))
        masks += (8<<(2*index))*low + (16<<(2*index))*high
    return masks.ravel(),carry.ravel()

def target_box(size,i,j):
    # Every interior point lies on the candidate zero strip, including boxes
    # with edges on its boundary. An open inequality may be equal at an edge.
    xa,xb,ya,yb = (F(v,size) for v in (i,i+1,j,j+1))
    return (0<=xa<xb<=HALF and EPS<=ya<yb<=F(3,8)
            and xb+yb<=F(7,12) and (yb<=F(1,4) or xa>=yb+START-F(1,4)))

def peeled(mask, sums, double):
    active = np.flatnonzero(mask)
    n = len(mask)
    while len(active):
        # Sum index modulo order plus a wrapped second coordinate. Terms with
        # identical endpoints have zero chord and are subtracted exactly.
        mid_counts = np.bincount(sums[np.ix_(active,active)].ravel(),minlength=n)
        mid_counts -= np.bincount(double[active],minlength=n)
        keep = mid_counts[double[active]]>0
        if np.all(keep):
            return active
        active = active[keep]
    return active

def run(size,orders,output):
    boxes = [(i,j) for i in range(size//2) for j in range((3*size+7)//8)
             if target_box(size,i,j)]
    covered = {}
    for m in orders:
        s = np.arange(m*m)
        r,c = s//m,s%m
        sums = (((r[:,None]+r[None,:])%m)*m+(c[:,None]+c[None,:])%m).astype(np.int32)
        double = np.diag(sums)
        vertices = {}
        def vertex(key):
            if key not in vertices:
                vertices[key]=membership(size,m,*key)
            return vertices[key]
        for i,j in boxes:
            if (i,j) in covered:
                continue
            corners=[vertex((i+di,j+dj)) for di,dj in product(range(2),repeat=2)]
            bits=reduce(np.bitwise_and,(t[0] for t in corners))
            same=reduce(np.bitwise_and,(t[1]==corners[0][1] for t in corners[1:]))
            mask=(bits!=0)&same
            mask[0]=True
            core=peeled(mask,sums,double)
            if len(core):
                assert np.any(core==0)
                covered[i,j]=m
        print("order",m,"covered boxes",len(covered),"physical area",F(len(covered),4*size*size),flush=True)
    if output:
        import json
        from pathlib import Path
        data={"size":size,"orders":orders,"boxes":[[i,j,m] for (i,j),m in sorted(covered.items())]}
        Path(output).write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")
    # A box outside both earlier regions leaves a full new contribution.
    def outside(i,j):
        xa,xb,ya,yb = (F(v,size) for v in (i,i+1,j,j+1))
        no_three = ya>=F(1,24) or xb<=HALF+XI-DELTA+ya
        no_five = (xb<=F(1,5) or xa>=F(2,5) or ya>=F(7,40) or
                   (ya>=F(1,20) and xb<=ya+F(3,20)+START))
        return no_three and no_five
    new = sum(outside(i,j) for i,j in covered)
    print("previously uncovered full boxes",new,"physical area",F(new,4*size**2))
    return covered

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size",type=int,default=64)
    parser.add_argument("--orders",type=int,nargs="+",default=[3,4,5,6,7,8,9,10,11,12,13,14,15,16])
    parser.add_argument("--output")
    a=parser.parse_args()
    run(a.size,a.orders,a.output)

