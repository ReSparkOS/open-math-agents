"""Verify unrestricted supporting planes in all 42 original flat trapezoids."""
import json
from fractions import Fraction as F
from math import lcm
from seam_height_range import ROOT, instance, grid_points, read_trapezoids


def check(rec):
    n=rec['n']
    _,keys,rows=instance(n,True,True,hard=True)
    values=list(map(F,rec['v']))
    den=lcm(*(v.denominator for v in values))
    z=[int(t*den) for t in values]
    for m,a,b,c in rows:
        assert z[a]+z[b]-2*z[m]>=den*c
    pts=grid_points(n,F(3,10),F(83,160))
    ids={k:i for i,k in enumerate(keys)}
    new=read_trapezoids('SeamPoleMass.lean')
    old=read_trapezoids('HorizonCornerBase.lean')
    idx=len(keys)
    checks=0
    for k,(l,r,a,b,c,d) in enumerate(new+old):
        group=[]
        for (i,j),(ix,iy) in pts.items():
            x=(F(3,10)+F(i,n))%1
            y=(F(83,160)+F(j,n))%1
            if l<x<r and a*x+b<y<c*x+d and (k<len(new) or F(13,50)*(x-F(191,300))<y):
                group.append((ids[2*i%n,2*j%n],ix,iy))
        for h,x,y in group:
            gx,gy=z[idx:idx+2]
            idx+=2
            for j,u,v in group:
                if j!=h:
                    assert z[j]>=z[h]+gx*(u-x)+gy*(v-y)
                    checks+=1
    assert idx==len(values)
    print(n,len(rows),'row inequalities and',checks,'supporting-plane inequalities')


if __name__=='__main__':
    for rec in json.loads((ROOT/'seam_supporting_planes.json').read_text()):
        check(rec)
