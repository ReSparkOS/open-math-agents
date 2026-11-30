"""Numerical pole/slant search using exact-form section integrals in a local parameter cell."""
from math import log, sqrt
from fractions import Fraction
from scipy.optimize import minimize


def area(d,L,xi,anchor,cut,debug=False):
    h,T=L-d,.25-d/2
    D=.5-h
    v=min((d-T)/2,D/2)
    H=h+v
    K=(H-D)/2
    C=L-xi
    m=C-.5
    if min(m,v,xi+.0000000001,D,anchor)<=0:
        return 0
    # The tangent to (m+r)/(2m+r) majorizes it for all r>=0.
    mu=m/(2*m+anchor)**2
    lam=(m+anchor)/(2*m+anchor)-mu*anchor
    g=1-2*xi*mu
    a0=T+xi*(lam+mu*D)
    delta=g*cut
    if not 0<=cut<.25-d/2 or delta>=.25-d/2: return 0
    a0-=delta
    a1=a0+g*v
    a2=L-H
    end=.5
    if not (0<a0<a1<=a2<.25 and 0<(h-D)/2<K<L-.5 and 0<C<=L and K<(L-.25)*(C-.5)/(C-.25)):
        return 0
    roof=[(0,a0,h,0),(a0,a1,h-a0/g,1/g),(a1,a2,H,0),(a2,end,L,-1)]
    I=sum((b-a)*(q+s*(a+b)/2) for a,b,q,s in roof)
    # Integral of R(a/2)*(C-a)/(C-a/2) on 0<a<1/2.
    base=0
    for a,b,r,s in roof:
        p,q=2*a,min(2*b,.5)
        if p>=q:
            continue
        s/=2
        base+=(q-p)*(2*(r+s*C)+s*(q+p))-2*C*(r+2*s*C)*log((C-p/2)/(C-q/2))
    corner=0
    mid=(h-D)/2
    for a,b,r,s in [(0,mid,0,0),(mid,K,a0+g*(D-h),2*g)]:
        # positive part of .5-C+n*(C-r-s*n)/(D+2*n)
        q0=(.5-C)*D
        q1=2*(.5-C)+C-r
        q2=-s
        cuts=[a,b]
        if q2:
            di=q1*q1-4*q0*q2
            if di>0:
                cuts.extend(x for x in [(-q1-sqrt(di))/(2*q2),(-q1+sqrt(di))/(2*q2)] if a<x<b)
        elif q1:
            z=-q0/q1
            if a<z<b: cuts.append(z)
        cuts.sort()
        for l,t in zip(cuts,cuts[1:]):
            x=(l+t)/2
            if q0+x*(q1+q2*x)<=0: continue
            M=q2/2; R=(q1-D*M)/2; K0=q0-D*R
            corner+=(t-l)*(M*(t+l)/2+R)+K0/2*log((D+2*t)/(D+2*l))
    A=.75-d/2; c=(3-L)/2
    old=(.25-(A-.5)**2)/2+(c-1)/2
    if debug:
        return dict(d=d,L=L,xi=xi,r=anchor,lam=lam,mu=mu,v=v,cut=cut,delta=delta,old=old,odd=I-corner,zero=I-base,corner=corner)
    return old+(3*I-2*corner-base)/4-delta*cut/2



if __name__=='__main__':
    import numpy as np
    from scipy.optimize import differential_evolution
    bounds=[(.265,.36),(.55,.66),(.00005,.03),(.001,.25),(.003,.08)]
    judge=lambda x:-area(*x)
    starts=[[13/42,8/13,1/98,3/32,33/1024],[.306,.614,.008,.08,.03],
       [.307,.612,.015,.11,.04],[.32,.623,.007,.07,.025]]
    fits=[]
    for x in starts:
        ans=minimize(judge,x,method='Nelder-Mead',bounds=bounds,options={'maxiter':2500,'xatol':1e-11,'fatol':1e-16})
        fits.append(ans)
    ans=differential_evolution(judge,bounds,seed=72,popsize=18,maxiter=160,tol=1e-10,polish=True)
    fits.append(ans)
    for result in sorted(fits,key=lambda z:z.fun):
        print(-result.fun,result.x,area(*result.x,debug=True))
        for denom in (72,128,256):
            q=[Fraction(float(y)).limit_denominator(denom) for y in result.x]
            print('rational',q,area(*(float(y) for y in q)))
