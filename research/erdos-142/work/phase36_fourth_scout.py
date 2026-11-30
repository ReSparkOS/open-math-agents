"""Exact area search for a fourth sheet at the nonsmooth vertex of a smaller corner."""
import contextlib
import io
from fractions import Fraction as F
import phase35_capped_referee as rr

C=F(2869,500000)
E=F(1,10**8)
def polycut(P,a,b,c):
    acc=[]
    for p,q in zip(P,P[1:]+P[:1]):
        h=a*p[0]+b*p[1]-c
        k=a*q[0]+b*q[1]-c
        if h>=0: acc.append(p)
        if h*k<0:
            t=h/(h-k)
            acc.append(tuple(u+t*(v-u) for u,v in zip(p,q)))
    return acc
def area(P):
    return abs(sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(P,P[1:]+P[:1])))/2
def mass_base(d):
    rr.D=d
    base,zero=rr.read_cells()
    total=sum(rr.lin_integral(t-m,v-b,l,r) for l,r,m,b,t,v in base)
    for l,r,t,v,m,b,g,p in zero:
        u=(r-l)/(r+l+2*p)
        total+=max(F(0), rr.lin_integral(t-m,v-b,l,r)+g*2*sum(u**(2*i+1)/(2*i+1) for i in range(12)))
    return total
def clipped(d,lam,margin=F(0)):
    p=[(F(0),F(0)),(d,F(0)),(d,d),(F(0),d)]
    # coordinates s=v+t, v. Basic patch: eta<v<s, s+v<c.
    for a,b,c in [(0,1,E),(1,-1,0),(-1,-1,-C)]:
        p=polycut(p,a,b,c)
    full=area(p)/4
    alpha=(2*lam+1)/4
    for a,b,c in [(lam,1-lam,lam*d+(1-lam)*C/4+margin),
                  (alpha,1-alpha,C/2+margin)]:
        p=polycut(p,a,b,c)
    return full,area(p)/4
def scan():
    best=(0,None)
    for i in range(3400,4550,10):
        d=F(i,10**6); base=mass_base(d)
        for j in range(51,100,2):
            lam=F(j,100)
            old,plus=clipped(d,lam,F(1,10**9))
            tot=base+3*old+plus
            if tot>best[0]: best=tot,(d,lam,base,old,plus)
    d,lam,b,old,plus=best[1]
    print('best',float(best[0]),'d',d,'lam',lam,'fourth',float(plus),'under previous',float(best[0])-0.297138235128103)
    for d in map(F,['.0037','.0039','.004','.0041','.0042','.0043','.0044','.0045']):
        old,new=clipped(d,F(7,10),F(1,10**9))
        print(d,'fourth',float(new),'total',float(mass_base(d)+3*old+new))
if __name__=='__main__':scan()
