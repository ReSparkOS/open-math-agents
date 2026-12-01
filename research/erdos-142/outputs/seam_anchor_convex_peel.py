"""Exact simultaneous test for every midpoint row and sampled flat-cell strong convexity."""
import sys
from fractions import Fraction as F
from seam_height_range import read_trapezoids
from seam_anchor_mesh import anchor_instance


def vertices(points):
    """Extreme vertices, omitting collinear points between extremes."""
    if len(points)<3:
        return set(points)
    pts=sorted(points)
    def lower(seq):
        out=[]
        for p in seq:
            while len(out)>=2:
                a,b=out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                out.pop()
            out.append(p)
        return out
    return set(lower(pts)+lower(reversed(pts)))


def check(n):
    den,sites,keys,rows=anchor_instance(n,True,False,geometry=True)
    old=read_trapezoids('HorizonCornerBase.lean')
    outer=read_trapezoids('SeamPoleMass.lean')
    groups=[]
    for k,(l,r,a,b,c,d) in enumerate(outer+old):
        group=[]
        for ix,iy,key in sites:
            x=F(ix,den);y=F(iy,den)
            if l<x<r and a*x+b<y<c*x+d and (k<len(outer) or F(13,50)*(x-F(191,300))<y):
                group.append((ix,iy,key))
        groups.append(group)
    live=set(range(len(keys)))
    stages=[]
    while live:
        protected={m for m,a,b,_ in rows if m in live and a in live and b in live}
        for group in groups:
            part=[p for p in group if p[2] in live]
            hull=vertices(part)
            protected.update(p[2] for p in part if p not in hull)
        if protected==live:
            break
        stages.append(len(live-protected))
        live=protected
    print(n,'physical sites',len(sites),'denominator',den,'layers',len(stages),
          'total removed',sum(stages),'remaining',len(live),flush=True)
    return stages,live


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or [16,32,48,64,96]):
        check(n)
