"""Check an interpolated modular midpoint at every vertex of a finite obstruction."""
import json
from fractions import Fraction as F
from pathlib import Path
from seam_seven_point_referee import read_trapezoids

ROOT=Path(__file__).resolve().parent
Q=(F(3,10),F(83,160))

def check(data, corners=((F(0),F(0)),), target=Q):
    outer=read_trapezoids('SeamPoleMass.lean')
    old=read_trapezoids('HorizonCornerBase.lean')
    cells=outer+old
    den=data['denominator']
    sites=[(F(x,den),F(y,den)) for x,y,_ in data['sites']]
    assert len(sites)==len(set(sites))==len(data['rows']) and target in sites
    radius=F(1)
    def in_chart(g,p):
        nonlocal radius
        if g==len(cells):
            assert p==target
            return
        assert 0<=g<len(cells) and p!=target
        l,r,a,b,c,d=cells[g]
        for tx,ty in corners:
            x,y=p[0]+tx,p[1]+ty
            margins=[x-l,r-x,(y-a*x-b)/(1+abs(a)),(c*x+d-y)/(1+abs(c))]
            if g>=len(outer):
                slope=F(13,50)
                margins.append((y-slope*(x-F(191,300)))/(1+slope))
            assert min(margins)>0
            radius=min(radius,min(margins))
    costs=[]
    for p,(_,_,chart),row in zip(sites,data['sites'],data['rows']):
        in_chart(chart,p)
        a=[F(0),F(0)]; b=[F(0),F(0)];weight=F(0)
        for i,j,s in row['terms']:
            assert 0<=i<len(sites) and 0<=j<len(sites)
            w=F(s);assert w>0
            in_chart(row['left'],sites[i]);in_chart(row['right'],sites[j])
            for k in (0,1):
                a[k]+=w*sites[i][k];b[k]+=w*sites[j][k]
            weight+=w
        assert weight==1
        assert all((a[k]+b[k]-2*p[k]).denominator==1 for k in (0,1))
        cost=sum((x-y)**2 for x,y in zip(a,b))
        assert cost>0
        costs.append(cost)
    return len(sites),min(costs),radius

if __name__=='__main__':
    data=json.loads((ROOT/'seam_convex_obstruction.json').read_text())
    print('sites, least chord cost, spare sup-norm margin:',check(data))
