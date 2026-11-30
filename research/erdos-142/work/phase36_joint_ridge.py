"""Joint ridge/roof/shoulder variation, rational positive-trim checks for the winning tile."""
from fractions import Fraction as F
from math import isqrt, log1p
from itertools import combinations_with_replacement
import argparse
from phase34_ridge_mass import model as published_model
from phase9_three_lift_certificate import polygon
from phase35_upper_corner_explore import TAGS, disjoint_mod
from phase19_shifted_area import axis_strips
from phase30_ridge_polygon_referee import log_bounds
from torus_polygons import hull, area, add, scale, cut, restrict

E=F(1,10**12)
ETA=F(1,10**8)
GAP=F(1,10**15)
SCALE=10**16

def limit(z):
    from phase34_ridge_opt import value
    L,delta,h,D=z
    if not (.57<=L<=7/12 and .042<=delta<=.055 and h>=0 and D>=0):
        raise ValueError("outside numerical study")
    H=(3*L-1)/2; R=.25-L/2+delta+h
    assert R/2<=D<=R and D<delta
    loss=D*D/2+(L-.5-H)*(D-H*log1p(D/H))
    patch=3*D*D/8-3*(D-R/2)**2/4
    return value([L,delta])-loss-h*h/2+patch

def stationary(L,delta):
    from math import sqrt
    H=(3*L-1)/2; T=L-.5; r=delta-T/2
    b=15*H+44*T-24*r
    D=48*r*H/(b+sqrt(b*b+5664*r*H))
    h=(6*D-3*r)/11
    return h,D

def optimize():
    from scipy.optimize import minimize, minimize_scalar
    for L in (.577,.57735,.578,.579,.580,.581,.582):
        def obj(delta):
            return -limit((L,delta,*stationary(L,delta)))
        res=minimize_scalar(obj,bounds=(.044,.052),method='bounded',options={'xatol':1e-12})
        print('fixed L',L,'optimum delta',float(res.x),'candidate limit',float(-res.fun))
    def outer(s):
        L=.5775+s[0]/1000; delta=.049+s[1]/1000
        return 1e6*(.29714-limit((L,delta,*stationary(L,delta))))
    ans=minimize(outer,[0.,0.],method='Nelder-Mead',options={'xatol':5e-7,'fatol':1e-9})
    L=.5775+float(ans.x[0])/1000; delta=.049+float(ans.x[1])/1000
    q=(L,delta,*stationary(L,delta))
    print('numerical stationary parameters',q,'limiting area',limit(q),flush=True)

def data_model(L,delta,e):
    half=F(1,2); c=(3-L)/2
    h=3*L-3*half; H=(3*L-1)/2; T=L-half+2*e-delta
    boxes=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    old=[polygon(boxes+sides) for sides in [
        [(1,0,half),(1,1,L),(-1,-1,-L-half),(2,1,half+L+delta)],
        [(1,0,half),(0,-1,2*e-half),(1,1,L+half+e)],
        [(-1,0,-half),(0,1,half),(1,1,L+half+e),(2,1,3*half-e)]]]
    strip=[(1,0,0),(-1,0,-half),(0,1,e),(0,-1,-H),(-1,-1,-L)]
    for i,j in ((1,0),(0,1)):
        for shoulder in [[(0,-1,-h)],[(0,1,h),(1,-1,T-h)]]:
            P=polygon(strip+shoulder)
            old.append([((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(P)])
    top=[(F(0),T,F(0),h),(T,T+H-h,F(1),h-T),
         (T+H-h,L-H,F(0),H),(L-H,half,F(-1),L)]
    assert all(0<=l<r<=half for l,r,_,_ in top)
    ans=sum(area(poly) for poly in old),top,L-e,old
    if F(29,50)<=L<=F(7,12) and F(11,250)<=delta<=F(47,1000):
        assert ans==published_model(L,delta,e)
    return ans

def data(L,delta,h,D):
    oldmass,top,C,polys=data_model(L,delta,E)
    A=(1+L)/2
    min5=min(2*x+y for x,y in polys[5])
    min0=min(2*x+y for x,y in polys[0])
    R=min5+min0-1-2*A+h
    assert R==F(1,4)-L/2+delta+E/2+h
    assert ETA<R/2<D<R-ETA and D<delta
    old5=polys[5]
    polys[5]=cut(old5,[(2,1,min5+h)])
    assert area(old5)-area(polys[5])==h*h/2
    base=[cell for p in polys for cell in axis_strips(p)]
    bmass=sum(area(p) for p in polys)
    zero=[]
    X=L/2
    knots=sorted({z for a,b,_,_ in top for j in (a,b) for z in (j,2*j) if 0<=z<=F(1,2)})
    for l,r in zip(knots,knots[1:]):
        mid=(l+r)/2
        _,_,w,t=next(v for v in top if v[0]<mid<v[1])
        _,_,s,v=next(v for v in top if v[0]<mid/2<v[1]); m=s/2
        xl=max(X+D,(1-r)/2+GAP); xr=(1-l)/2-GAP
        if xl>=xr:continue
        u,bhi=-(1+w),(2-L+w+t)/2
        slo,blo=-(1+2*(1+E)*m),(2-L+E+(1+E)*(2*m+2*v+2*C*m))/2
        g,p=(1+E)*C*(v+2*C*m)/2,C-F(1,2)
        zero.append((xl,xr,u,bhi,slo,blo,g,p))
    pp=restrict(hull([(A+ETA,1),(A+D,1),(A+D,1-D+ETA)]),
                lambda w: R-(2*w[0]+w[1]-1-2*A))
    extra=3*area(pp)/4
    assert extra==3*(D-ETA)**2/8-3*(D-R/2)**2/4
    return polys,base,zero,A,R,pp,bmass+extra

def check(L,delta,h,D,mode):
    polys,base,zero,A,R,pp,total=data(L,delta,h,D)
    old=polys.copy()
    for l,r,t,v,m,b,g,p in zero:
        assert 0<l+p<r+p and g>=0
        ratio=(r-l)/(2*p+r+l)
        loglo=2*sum(ratio**(2*i+1)/(2*i+1) for i in range(10))
        total+=max(F(0),(r-l)*((t-m)*(l+r)/2+v-b)+g*loglo)
        for k in range(2):
            l0=l+(r-l)*F(k,2); r0=l+(r-l)*F(k+1,2)
            old.append(hull([(s,t*s+v) for s in (l0,r0)]+[(s,m*s+b-g/(s+p)) for s in (l0,r0)]))
    mass=F((total*SCALE).__floor__(),SCALE)
    coef=F(isqrt((4*SCALE**2*log_bounds(1/mass)[1]/log_bounds(F(2))[0]).__floor__())+1,SCALE)
    print('parameters L displacement notch depth',L,delta,h,D,flush=True)
    print('roof',R,'affine sections',len(base),'reciprocal sections',len(zero),flush=True)
    print('certified area lower',mass,format(float(mass),'.16f'),'coefficient upper',coef,format(float(coef),'.15f'),flush=True)
    if mode=='hulls':
        for i,j in combinations_with_replacement(range(len(old)),2):
            if not disjoint_mod(pp,add(old[i],old[j])): raise ValueError(('old-old',i,j))
        bad=cut(add(scale(pp,2),scale(pp,-1)),[(1,1,1+A)])
        for name,shape in [('disjoint',pp),('mixed',bad)]:
            for i,j in TAGS:
                lifted=scale(shape,F(1,2),(F(i,2),F(j,2)))
                for k,o in enumerate(old):
                    if not disjoint_mod(lifted,o): raise ValueError((name,i,j,k))
        print('rational Minkowski tests passed',flush=True)
    elif mode=='exact':
        import phase35_capped_referee as referee
        referee.A,referee.D,referee.eta,referee.cap=A,D,ETA,R
        referee.check_geometry(base,zero,2,True)
    return mass,coef

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--optimize',action='store_true')
    ap.add_argument('--mode',choices=('mass','hulls','exact'),default='mass')
    ap.add_argument('params',nargs='*',type=F)
    a=ap.parse_args()
    if a.optimize:optimize()
    p=a.params or [F(153,265),F(35,702),F(1,365),F(9,848)]
    check(*p,a.mode)
