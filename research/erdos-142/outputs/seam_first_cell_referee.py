"""Check the exact dual against all score variables and all three affine coefficients."""
import json
from collections import defaultdict
from fractions import Fraction as F
from seam_height_range import ROOT, instance, grid_points, read_trapezoids


def check(name):
    data=json.loads((ROOT/name).read_text())
    n=data['n']
    _,keys,rows=instance(n,True,True,hard=True)
    points=grid_points(n,F(3,10),F(83,160))
    ids={k:i for i,k in enumerate(keys)}
    l,r,a,b,c,d=read_trapezoids('SeamPoleMass.lean')[0]
    eq=[]
    for (i,j),(ix,iy) in points.items():
        x=(F(3,10)+F(i,n))%1
        y=(F(83,160)+F(j,n))%1
        if l<x<r and a*x+b<y<c*x+d:
            eq.append((ids[2*i%n,2*j%n],ix,iy))
    coeff=defaultdict(F)
    rhs=F(0)
    k=len(keys)
    hinge=n==96
    for i,raw in data['weights']:
        weight=F(raw)
        if i<len(rows):
            assert weight>0
            m,a,b,c=rows[i]
            coeff[a]+=weight
            coeff[b]+=weight
            coeff[m]-=2*weight
            rhs+=c*weight
        else:
            h,ix,iy=eq[i-len(rows)]
            coeff[h]+=weight
            coeff[k]-=weight*ix
            coeff[k+1]-=weight*iy
            coeff[k+2]-=weight
            if hinge:
                # In this grid the scaled fixed physical bend is max(0,-320 ix+1280 iy+7200).
                assert -67*n+320*(F(3*n,10)%1-4*(F(83*n,160)%1))==-7200
                coeff[k+3]-=weight*max(0,-320*ix+1280*iy+7200)
    if hinge:
        extra=F(data['extra'])
        assert extra>=0
        coeff[k+3]+=extra
    assert rhs==1 and all(x==0 for x in coeff.values())
    print(n,len(data['weights']),'weights; all coefficients zero; required gain',rhs)


if __name__=='__main__':
    check('seam_first_cell_dual.json')
    check('seam_fixed_hinge_dual.json')
