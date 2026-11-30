"""Check the 15-row all-height obstruction with rational arithmetic only.

Usage: python work/phase37_check_notch_cycle.py
Inputs: phase37_notch_cycle.json and the original affine witness JointCornerBase.lean.
The six upper trapezoids are the leftCell/rightCell formulas of JointCornerMass.lean.
"""
from fractions import Fraction as F
from pathlib import Path
import json,re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def cells():
    raw=(ROOT/'outputs'/'JointCornerBase.lean').read_text(encoding='utf-8-sig')
    linear=[list(map(F,re.findall(r'-?\d+(?:/\d+)?',row))) for row in re.findall(r'Cell\.mk (.+?),?$',raw,re.M)]
    assert len(linear)==18 and all(len(c)==6 for c in linear)
    A=F(209,265);D=F(9,848);eta=F(1,10**8);R=F(37801900001358019,2716038000000000000)
    for i,j in [(0,0),(0,1),(1,0)]:
        linear.extend([[(A+eta+i)/2,(A+R/2+i)/2,-1,(1+A+eta+i+j)/2,0,F(1+j,2)],
                       [(A+R/2+i)/2,(A+D+i)/2,-1,(1+A+eta+i+j)/2,-2,(1+2*A+R+2*i+j)/2]])
    return linear

def cross(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def main():
    data=json.loads((HERE/'phase37_notch_cycle.json').read_text())
    cs=cells();q,r=data['moduli'];sites=data['sites'];rows=data['rows'];weights=data['weights']
    n=len(sites)
    assert n==len(rows)==len(weights)==15 and len({(x,y) for x,y,*_ in sites})==n
    L=F(153,265);e=F(1,10**12);h=F(1,365);c=(3-L+e)/2
    walls=[(1,0,F(1,4)),(1,1,c),(-2,-1,-F(1,4)-c-h)]
    assert sites[0]==[0,0,-1,0,0]
    for i,j,k,u,v in sites[1:]:
        assert 0<=i<q and 0<=j<r and 0<=k<len(cs)
        l,b,m,B,M,U=cs[k];a=F(i,q)-u;t=F(j,r)-v
        walls.extend([(1,0,l-a),(-1,0,a-b),(-m,1,B-t+m*a),(M,-1,t-U-M*a)])
    V=[tuple(map(F,p)) for p in data['validity_polygon']]
    assert len(V)==4 and all(cross(V[i],V[(i+1)%4],v)>0 for i in range(4) for j,v in enumerate(V) if j not in (i,(i+1)%4))
    for a,b,c in walls:
        slack=[a*x+b*y-c for x,y in V]
        assert min(slack)>=0 and max(slack)>0
    vol=sum(x*Y-y*X for (x,y),(X,Y) in zip(V,V[1:]+V[:1]))/2
    assert vol==F(data['area']) and vol>F(1,4000000)
    (x,y),(X,Y)=[tuple(map(F,v)) for v in data['rectangle']]
    assert X>x and Y>y and (X-x)*(Y-y)==F(1,25000000)
    for P in [(x,y),(X,y),(x,Y),(X,Y)]:
        assert all(cross(V[i],V[(i+1)%4],P)>0 for i in range(4))
    bal=[0]*n
    for (a,b,c),weight in zip(rows,weights):
        assert type(weight) is int and weight>0 and a!=c and all(0<=i<n for i in [a,b,c])
        for k,m in enumerate([q,r]):
            assert (sites[a][k]+sites[c][k]-2*sites[b][k])%m==0
        bal[a]+=weight;bal[c]+=weight;bal[b]-=2*weight
    assert bal==[0]*n
    print('strict physical rows:',len(rows),'distinct sites:',n,'integer weight sum:',sum(weights))
    print('coefficient of every height after summing:',bal)
    print('valid open area:',vol)
    print('fraction of full notch:',2*vol/h**2)
    print('contained open square area: 1/25000000')
if __name__=='__main__':
    main()
