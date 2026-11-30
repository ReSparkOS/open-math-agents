from math import log,sqrt
from fractions import Fraction as Q
from scipy.optimize import minimize

def value(z):
    L,d=z; T=L-.5; h=3*T; V=1-1.5*L; H=h+V; U=L-H
    total=(.25-T*T)/2+(1-L)/4-d*d/2
    for x,y,s,b in [(0,T-d,0,h),(T-d,U-d,1,h-T+d),(U-d,U,0,H),(U,.5,-1,L)]:
        for l,r,lo in ((x,min(.25,y),True),(max(.25,x),y,False)):
            if r<=l:continue
            I=(r-l)*(b+s*(l+r)/2)
            total+=-I/4-(r-l)*s*L/2+L*(b+s*L)*log((L-l)/(L-r))/2 if lo else 3*I/4
    return total
if __name__=='__main__':
    ans=minimize(lambda z:-value(z),[18/31,23/500],method='Nelder-Mead',options={'xatol':1e-14,'fatol':1e-16})
    print(ans.x, -ans.fun, 2*sqrt(log(1/(-ans.fun))/log(2)),value([18/31,23/500]))
    for d in (50,100,250,1000,3000):
        p=[Q(float(u)).limit_denominator(d) for u in ans.x]
        print(p,value(list(map(float,p))))
