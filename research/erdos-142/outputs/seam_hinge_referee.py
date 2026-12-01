"""Verify one fixed physical bend against every uncovered-row constraint on each stored grid."""
import json
from fractions import Fraction as F
from math import lcm
from seam_height_range import ROOT, instance, grid_points, read_trapezoids


def check(rec):
    n=rec['n']
    _,keys,rows=instance(n,True,True,hard=True)
    values=list(map(F,rec['values']))
    assert len(values)==len(keys)+4
    denom=lcm(*(v.denominator for v in values))
    z=[int(v*denom) for v in values]
    for m,a,b,cost in rows:
        assert z[a]+z[b]-2*z[m]>=denom*cost
    fx=F(3*n,10)%1
    fy=F(83*n,160)%1
    normalx,normaly,offset=rec['hinge']
    assert (normalx,normaly)==(-320,1280) and offset==-67*n+320*(fx-4*fy)
    sx,sy,constant,weight=z[-4:]
    assert weight>=0
    ids={k:i for i,k in enumerate(keys)}
    cell=read_trapezoids('SeamPoleMass.lean')[0]
    l,r,a,b,c,d=cell
    count=0
    for (i,j),(ix,iy) in grid_points(n,F(3,10),F(83,160)).items():
        x=(F(3,10)+F(i,n))%1
        y=(F(83,160)+F(j,n))%1
        if l<x<r and a*x+b<y<c*x+d:
            bend=max(0,normalx*ix+normaly*iy-offset)
            assert bend==320*n*max(0,4*y-x+F(67,320))
            assert z[ids[2*i%n,2*j%n]]==sx*ix+sy*iy+constant+weight*bend
            count+=1
    print(n,count,'first-cell samples,',len(rows),'row inequalities')


if __name__=='__main__':
    for rec in json.loads((ROOT/'seam_first_cell_hinge.json').read_text()):
        check(rec)
