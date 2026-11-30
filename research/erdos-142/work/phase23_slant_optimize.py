"""Numerical pole/slant search using exact-form section integrals in a local parameter cell."""
from math import log, sqrt
from fractions import Fraction
from scipy.optimize import minimize


def area(d,L,xi,anchor,debug=False):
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
    a1=a0+g*v
    a2=L-H
    end=.5
    if not (0<a0<a1<=a2<.25 and 0<(h-D)/2<K<L-.5 and 0<C<=L and K<H*(C-.5)/(C-.25)):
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
        return dict(d=d,L=L,xi=xi,r=anchor,lam=lam,mu=mu,v=v,old=old,odd=I-corner,zero=I-base,corner=corner)
    return old+(3*I-2*corner-base)/4


if __name__=='__main__':
    init=[17/56,49/80,1/256,.095]
    print('initial',area(*init),area(*init,debug=True))
    obj=lambda values: -area(*values)
    bounds=[(.297,.313),(.599,.633),(.00005,.014),(.00001,.21)]
    fits=[]
    for start in (init,[.306,.616,.006,.075],[.3035,.615,.006,.04]):
        solve=minimize(obj,start,method='Nelder-Mead',bounds=bounds,
                 options={'maxiter':1600,'xatol':1e-12,'fatol':1e-15})
        fits.append(solve)
    best=min(fits,key=lambda fit:fit.fun)
    x=best.x
    print('best',-best.fun,area(*x,debug=True))
    for lim in (64,128,256):
        q=[Fraction(float(v)).limit_denominator(lim) for v in x]
        print('trial rational',q,area(*(float(y) for y in q)))

