"""Numerical pilot for a paired slant and the score C=L-xi."""
from scipy.integrate import quad


def trial(xi,L=49/80,d=17/56,v=107/1120):
    A,B,c=.75-d/2,1.25-d/2,(3-L)/2
    h,T,D=L-d,B-1,.5-L+d
    H,K=h+v,(h+v-D)/2
    C=L-xi; e=L-.5
    # Tangent majorant of (m+D')/(2m+D') as D'=2(c-s) ranges in [0,D].
    anchor=D/2
    m=e-xi
    slope=m/(2*m+anchor)**2
    intercept=(m+anchor)/(2*m+anchor)-anchor*slope
    tau_B=xi*(intercept+slope*D)
    eta=1-2*xi*slope
    def amin(n):
        return T+tau_B+eta*(n-h) if n>h else 0
    def roof(a):
        return min(H,L-a,h+max(0,(a-T-tau_B)/eta))
    def odd(n):
        hi=min(.5,L-n)
        if n<K:
            z=D+2*n
            hi=min(hi,C-n*(C-amin(z))/z)
        return max(0,hi-amin(n))
    def zero(a):
        upper=roof(a)
        lower=roof(a/2)*(C-a)/(C-a/2)
        if lower<K:
            # The pilot is used only while the zero sheet misses the guard.
            raise ValueError((a,lower,K))
        return max(0,upper-lower)
    def integrate(fun,lo,hi,breaks):
        return quad(fun,lo,hi,points=sorted(x for x in set(breaks) if lo<x<hi),
                    epsabs=2.e-13,epsrel=2.e-13,limit=100)[0]
    cuts=[(h-D)/2,K,h,L-.5,(C-.5)*D/(1-C)]
    odd_area=integrate(odd,0,H,cuts)
    switch=T+tau_B+eta*(H-h)
    breaks=[T+tau_B,switch,L-H]
    zero_area=integrate(zero,0,.5,breaks+[2*a for a in breaks])
    old=(.25-(A-.5)**2)/2+(c-1)/2
    return old+(2*odd_area+zero_area)/4


if __name__=="__main__":
    original=trial(0)
    for x in [0,.00001,.0001,.0005,.001,.002,.003,.004,.006,.008,.01]:
        try:
            new=trial(x)
            print(x,new,new-original)
        except ValueError as err:
            print(x,"pilot zero-corner overlap",err)
