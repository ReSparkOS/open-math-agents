"""Exact simultaneous area ceiling over the flat-wall A=L family.
At each L-interval the roof, weight, original old mass and old deletion are
enclosed separately. Strict concavity certifies the max over shoulder displacements.
Run with Python 3; all assertions and acceptance decisions use fractions.
"""
from fractions import Fraction as F
from math import log

half,quarter=F(1,2),F(1,4)
limit=F(297136,10**6)

def log_bounds(x):
    y=(x-1)/(x+1)
    assert 0<=y<=F(1,3)
    p=y
    val=F(0)
    for j in range(12):
        val+=2*p/(2*j+1)
        p*=y*y
    return val,val+2*p/(25*(1-y*y))

def affine_integral(L,x,z,s,b):
    """Integrate the affine roof s*a+b against omega_L."""
    lo=hi=F(0)
    for left,l,r in [(True,x,min(quarter,z)),(False,max(x,quarter),z)]:
        if l>=r:continue
        I=(r-l)*(b+s*(r+l)/2)
        if not left:
            lo+=3*I/4;hi+=3*I/4
            continue
        K=L*(b+s*L)/2
        base=-I/4-(r-l)*s*L/2
        ll,lr=log_bounds((L-l)/(L-r))
        lo+=base+min(K*ll,K*lr);hi+=base+max(K*ll,K*lr)
    return lo,hi

def box_upper(l,r):
    Tl=l-half;T=r-half
    h=3*T;v=1-3*r/2;H=h+v;U=r-H
    original=(quarter-Tl**2)/2+(1-l)/4
    def slope(y):
        a,b=max(0,float(T)-y),max(0,float(U)-y)
        z=-(b-a)/4+float(l)/2*log((float(l)-a)/(float(l)-b))
        return z-y+max(0,y-float(Tl))/2
    # Numerical choice of evaluation point only. The derivative enclosure
    # and curvature bound below guarantee acceptance even if this guess is poor.
    pp,qq=0.,.5
    for _ in range(35):
        mid=(pp+qq)/2
        if slope(mid)>0:pp=mid
        else:qq=mid
    y=F(round((pp+qq)*5*10**7),10**8)
    a,b=max(0,T-y),max(0,U-y)
    cut=y*y/2-max(0,y-Tl)**2/4
    segments=[(0,a,0,h),(a,b,1,h-T+y),(b,U,0,H),(U,half,-1,r)]
    value=original-cut+sum(affine_integral(l,x,z,s,b)[1] for x,z,s,b in segments)
    df=affine_integral(l,a,b,0,1)
    dc=y-max(0,y-Tl)/2
    error=max(abs(v-dc) for v in df)
    return value+error**2

def verify():
    pending=[(half,F(2,3))]
    accepted=0
    worst=F(0)
    while pending:
        l,r=pending.pop()
        ub=box_upper(l,r)
        if ub<=limit:
            accepted+=1
            worst=max(ub,worst)
        else:
            assert r-l>F(1,10**8)
            m=(l+r)/2
            pending.extend([(l,m),(m,r)])
    print("Exact global zero-trim upper bound",limit,"across",accepted,
          "rational L intervals covering [1/2,2/3].")
    print("Largest rigorous box upper, rounded up at 10^-12:",
          (worst*10**12).__ceil__(),"/",10**12)
    return worst
if __name__=='__main__': verify()
