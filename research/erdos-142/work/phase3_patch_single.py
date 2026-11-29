"""Exact continuum upper test for arbitrary local fibre-mask replacements.

Use a finite subgroup of the torus whose nonzero quotient sites are too far
apart to land twice in the base window. For each variable fibre, the other
sites of its entire translated section retain their old memberships. The
piecewise-polygon geometry makes counting the resulting bound exact.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import json
import math
import numpy as np


# Triangulate a grid square by x+y=1 and 2x+y=1,2. Values below are
# barycentres in sixths of a cell. All four open triangles have equal area.
SAMPLES = ((1,2),(3,2),(3,4),(5,4))


def membership(x,y,den):
    """EHPS limiting polygons, ignoring their boundaries."""
    s=x+y
    return (((2*x>=den) & (3*s>2*den) & (6*s<7*den))
           | ((2*x>=den) & (2*y<den) & (6*s>7*den) & (12*s<17*den))
           | ((2*x<den) & (2*y>=den) & (6*s>7*den) & (12*s<17*den) & (2*(2*x+y)>3*den)))


class Section:
    def __init__(self,q):
        assert q%2==0
        self.q=q
        self.x,self.y=np.indices((q,q)).reshape(2,-1)
        n=q//2
        self.fibre=(self.x%n)*n+self.y%n
        self.projection=[np.nonzero(self.fibre==c)[0] for c in range(n*n)]
        a,b=np.indices((n,n)).reshape(2,-1)
        self.reflect=(((2*a[:,None]-self.x)%q)*q+(2*b[:,None]-self.y)%q).astype(int)
        self.distinct=(self.reflect!=np.arange(q*q))
        self.tags=np.array([0,n,q*n,q*n+n])

    def feasible(self,points):
        if not points.any(): return True
        # List actual triples once and peel with vectorized tests on compact
        # lists. The coordinates of repeated endpoints are already tied.
        cs,x=np.nonzero(self.distinct & points[None,:] & points[self.reflect])
        z=self.reflect[cs,x]
        active=np.bincount(self.fibre[points],minlength=len(self.projection))>0
        used=active[cs] & (x<z)
        c=cs[used]; a=self.fibre[x[used]]; b=self.fibre[z[used]]
        while len(c):
            nxt=np.bincount(c,minlength=len(active))>0
            if np.array_equal(nxt,active): return False
            active=nxt
            keep=active[a] & active[b]
            c,a,b=c[keep],a[keep],b[keep]
        return True

    def options(self,px,py,D,options):
        assert D%self.q==0
        step=D//self.q
        P=membership((px+self.x*step)%D,(py+self.y*step)%D,D)
        old=sum((1<<t) for t,i in enumerate(self.tags) if P[i])
        retained=0
        for i in reversed(range(16)):
            if options>>i&1 and not retained>>i&1:
                P[self.tags]=[i>>k&1 for k in range(4)]
                if self.feasible(P):
                    for sub in range(16):
                        if sub&i==sub: retained |= (1<<sub)
        return old,retained&options


def run(qs,outfile):
    # Polygons change only on x, y, x+y or 2x+y equal to multiples
    # of 1/L, including after a subgroup translation.
    L=math.lcm(12,*qs)
    models=[Section(q) for q in qs]
    counts=Counter(); table={}
    for i,j,k in product(range(L//2),range(L//2),range(4)):
        dx,dy=SAMPLES[k]
        options=65535
        for model in models:
            old,options=model.options(6*i+dx,6*j+dy,6*L,options)
        assert options>>old&1
        best=max(s.bit_count() for s in range(16) if options>>s&1)
        counts[old.bit_count(),best]+=1
        table[f"{i},{j},{k}"]=[old,options]
    print("L,qs:",L,qs,"counts (old,maximum):",dict(sorted(counts.items())),flush=True)
    data=dict(mesh=L,orders=qs,sample_sixths=SAMPLES,states=table)
    if outfile: outfile.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")
    return table


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("orders",type=int,nargs="+")
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    run(args.orders,args.output)
