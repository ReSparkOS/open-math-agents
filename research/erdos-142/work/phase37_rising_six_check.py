"""Verify both successive seam extensions at a jointly retuned ridge point."""
from fractions import Fraction as F
from phase36_joint_ridge import data,check,E,ETA
import phase37_tilted_retune as m
from torus_polygons import cut,scale,rect

def evaluate(L,d,h,D,c,t,kappa=F(2),pole=None,exponent=10000):
    polys,_,zero,A,R,corner,_=data(L,d,h,D)
    b=A+R/2
    mass0,_=check(L,d,h,D,'exact')
    top=[scale(corner,F(1,2),(F(i,2),F(j,2))) for i,j in ((0,0),(0,1),(1,0))]
    old=polys+top
    for l,r,M,B,k,z,g,p in zero:
        h1=k*l+z-g/(l+p);h2=k*r+z-g/(r+p)
        lo=(h2-h1)/(r-l)
        hold=cut(rect(l,r,0,1),[(-lo,1,h1-l*lo),(M,-1,-B)])
        if hold:old.append(hold)
    keep=m.SITES
    m.SITES=old
    try:res=m.test(b,c,t,slanted=True,kappa=kappa,perspective=pole is not None)
    finally:m.SITES=keep
    if res!=('pass',):
        print('second-layer blocker',res,flush=True)
        return None
    if pole is not None:
        # f=Y/(X-pole), J=Y^k/(X-pole)^(k-1). On all routine rows 2Ym <= Ye.
        # On the exceptional 01 row 2Xm-Xe>=1 and the cap imposes Ym < 2b-1-Xe.
        # Its extra gate is Ye>kappa*(2b-1-Xe).
        a=F(1,2);l=2*b-1
        assert pole<a<l<b and 0<kappa<1
        gain=min(2*(a-pole)/(b-pole),kappa*(b-pole)/(l-pole))
        assert gain>1
        assert (1+exponent*(gain-1))*(a-pole)/(b-pole)>2
        print('exact positive perspective gains',gain,'pole',pole,'power',exponent)
    _,extra,cost=m.mass(b,c,t,slanted=True,kappa=kappa)
    floor,coef=m.bracket(mass0+extra-cost-F(1,10**17)*(1-c)**2/2)
    print('second-layer exact pass:',L,d,h,D,c,t,'b',b,'kappa',kappa,'first mass',mass0,'second total',floor,'coefficient',coef)
    return floor,coef

if __name__=='__main__':
    import sys
    if len(sys.argv)>1: params=tuple(map(F,sys.argv[1:]))
    else:
        L,d,h,c,t=F(7,12),F(1,20),F(17,727),F(437,678),F(123,721)
        r=d-(L-F(1,2))/2+E/2+h
        D=F(14,19)*r
        params=(L,d,h,D,c,t)
    evaluate(*params)
