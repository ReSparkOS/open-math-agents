"""Verify the expanded G11 obstruction using only exact integer tests on physical points."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json
from seam_seven_point_referee import read_trapezoids

def verify():
    root=Path(__file__).resolve().parent
    outer=read_trapezoids('SeamPoleMass.lean')
    cells=outer+read_trapezoids('HorizonCornerBase.lean')
    data=json.loads((root/'seam_physical_midpoint_core.json').read_text())
    points=[(F(r[0]),F(r[1])) for r in data]
    assert len(data)==len(set(points))
    den=lcm(*(v.denominator for p in points for v in p))
    sites=[(int(x*den),int(y*den)) for x,y in points]
    extra=[]
    for i,(_,_,g,left,right) in enumerate(data):
        assert 0<=left<len(sites) and 0<=right<len(sites) and left!=right
        assert all((u+v-2*m)%den==0 for u,v,m in zip(sites[left],sites[right],sites[i]))
        x,y=points[i]
        if g==42:
            assert (x,y)==(F(3,10),F(83,160))
            extra.append(i)
            continue
        assert 0<=g<len(cells)
        l,r,a,b,c,d=cells[g]
        for dx in (-F(1,100000),F(1,100000)):
            for dy in (-F(1,100000),F(1,100000)):
                u,v=x+dx,y+dy
                assert l<u<r and a*u+b<v<c*u+d
                if g>=len(outer):
                    assert F(13,50)*(u-F(191,300))<v
    assert len(extra)==1
    remaining=set(range(len(sites)))-set(extra)
    # Negative control using the chosen rows only.
    while remaining:
        nxt={i for i in remaining if data[i][3] in remaining and data[i][4] in remaining}
        assert nxt!=remaining
        remaining=nxt
    print(f'{len(data)} distinct physical points, every midpoint strict, one extra point')
    print('all retained chart inclusions verified on the closed translation square')

if __name__=='__main__':verify()
