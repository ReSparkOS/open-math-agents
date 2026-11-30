"""Outward real enclosures for the derivative of occupied area versus shoulder displacement."""
from fractions import Fraction as F
from phase25_active_corner import p,OLD,active_intervals,ell,cost

def guard_part(n0,n1,g,b,delta):
    # left(D+2n)-delta = e + 2*g*n
    e=b+g*p.D-delta
    assert 0<=e+2*g*n0 and e+2*g*n1<=p.C0
    def quadratic(n):
        return n*(p.C0-e-2*g*n)-(p.C0-F(1,2))*(p.D+2*n)
    peak=(p.C0-e-2*(p.C0-F(1,2)))/(4*g)
    cuts=sorted({n0,n1}|({peak} if n0<peak<n1 else set()))
    def integral(l,r):
        if l==r:return F(0),F(0)
        low,high=p.logrange((p.D+2*r)/(p.D+2*l))
        return (r-l)/2-p.D*high/4,(r-l)/2-p.D*low/4
    lo=hi=F(0)
    for l,r in zip(cuts,cuts[1:]):
        fl,fr=quadratic(l),quadratic(r)
        if max(fl,fr)<=0:continue
        if min(fl,fr)>=0:glo,ghi=integral(l,r)
        else:
            a,b=l,r
            for _ in range(45):
                m=(a+b)/2
                if (fl>=0)==(quadratic(m)>=0):a=m
                else:b=m
            if fl>=0:glo,ghi=integral(l,a)[0],integral(l,b)[1]
            else:glo,ghi=integral(b,r)[0],integral(a,r)[1]
        lo+=glo;hi+=ghi
    return lo,hi

def derivative(delta):
    p.eps,p.C=F(0),p.C0
    p.profile.slants=[(b-delta,g) for b,g in OLD]
    try: intervals=p.profile.roof_intervals()
    finally:p.profile.slants=list(OLD)
    top=zero_lo=zero_hi=F(0)
    for l,r,s,b in intervals:
        if s<=0:continue
        top+=s*(r-l)
        left,right=2*l,min(F(1,2),2*r)
        if left<right:
            lo,hi=p.logrange((p.C-left/2)/(p.C-right/2))
            zero_lo+=s*(2*(right-left)-2*p.C*hi)
            zero_hi+=s*(2*(right-left)-2*p.C*lo)
    glo=ghi=F(0)
    for a,b,line,g in active_intervals():
        lo,hi=guard_part((a-p.D)/2,(b-p.D)/2,g,line,delta)
        glo+=lo;ghi+=hi
    price=cost(delta)[1]
    dl=(3*top-zero_hi-2*ghi)/4-price
    dh=(3*top-zero_lo-2*glo)/4-price
    return dl,dh

if __name__=='__main__':
    g=min(g for _,g in OLD)
    def signal(q):
        a,b=derivative(q*g);den=10**9
        print("v",q,"area derivative wrt delta",(a*den).__floor__(),(b*den).__ceil__(),"over",den)
        return a,b
    for i in (16,32,33,34):signal(F(i,1024))
    low,high=F(32,1024),F(34,1024)
    assert derivative(low*g)[0]>0 and derivative(high*g)[1]<0
    for _ in range(18):
        q=(low+high)/2
        l,r=derivative(q*g)
        if l>0:low=q
        elif r<0:high=q
        else:raise ValueError((q,l,r))
    signal(low);signal(high)
