"""Independent rational measure certificate for the positive-trim paired slant."""
from fractions import Fraction as F
from math import isqrt


def logrange(x):
    assert x>=1
    y=(x-1)/(x+1)
    p=y
    total=0
    for i in range(75):
        total+=2*p/(2*i+1)
        p*=y*y
    return total,total+2*p/(151*(1-y*y))


def bounds():
    L,h,T,D,H,K=map(F,("49/80","173/560","11/112","107/560","453/1120","239/2240"))
    A,B,c=map(F,("67/112","123/112","191/160"))
    xi=F(1,256); C0=L-xi
    e=F(1,10**9); C=C0+e
    tau_B=xi*(F(11,20)+F(9,8)*2*(c-B))
    slope=1-2*xi*F(9,8)
    start=T+tau_B; stop=start+slope*(H-h); turn=L-H
    assert 0<start<stop<turn<F(1,4)
    assert K<L-F(1,2) and e<(h-D)/2<K
    roof=[(0,start,0,h),(start,stop,1/slope,h-start/slope),
          (stop,turn,0,H),(turn,F(1,2),-1,L)]
    def area_line(p,q,m,b):
        return (q-p)*(b+m*(p+q)/2)
    uncut=sum(area_line(p,q,m,b) for p,q,m,b in roof)
    # Integrate U(a/2)*(C-a)/(C-a/2) by exact elementary primitives.
    zlo=zhi=0
    for p,q,m,b in roof:
        l,r=2*p,min(2*q,F(1,2))
        if l>=r: continue
        m=F(m)/2
        rat=(r-l)*(2*(b+m*C)+m*(r+l))
        coeff=2*C*(b+2*m*C)
        v,w=logrange((C-F(l)/2)/(C-F(r)/2))
        zlo+=rat-max(coeff*v,coeff*w)
        zhi+=rat-min(coeff*v,coeff*w)
    # In each subinterval n/(D+2n) increases while C0-E(n) decreases.
    # Bounds are rounded outwards to avoid accumulating large denominators.
    # E has a jump right after the first range; the endpoint has zero area.
    mesh=16384
    unit=10**19
    lo_n=hi_n=0
    mid=(h-D)/2
    for l,r,tall in ((e,mid,False),(mid,K,True)):
        w=(r-l)/mesh
        for i in range(mesh):
            a=l+w*i
            b=a+w
            z=D+2*a
            Z=D+2*b
            E=lambda y: start+slope*(y-h) if tall else F(0)
            bottom=F(1,2)-C0+a*(C0-E(Z))/z
            top=F(1,2)-C0+b*(C0-E(z))/Z
            lo_n+=(max(0,bottom)*w*unit).__floor__()
            hi_n+=(max(0,top)*w*unit).__ceil__()
    cut_lo,cut_hi=F(lo_n,unit),F(hi_n,unit)
    assert 0<cut_lo<cut_hi
    # Both old upper intervals have combined width 1/2-e; no contribution
    # of the paired shift survives on a fixed old level.
    old=(F(1,4)-(A-F(1,2))**2)/2+(c-1)/2-e/2-e*(c-B-e)
    odd_lo,odd_hi=uncut-e/2-cut_hi,uncut-e/2-cut_lo
    # The score test excludes a possible interval where its lower boundary
    # exceeds U. Counting negative widths is a lower bound. At t=0 this
    # cannot happen since U(a)/(C-a) is increasing on all four segments.
    # The lower guard and eta never meet candidate zeros (separate referee).
    zero_lo=uncut-(1+e)*zhi
    zero_hi=uncut-(1+e)*zlo+e*H/2
    lo=old+(2*odd_lo+zero_lo)/4
    hi=old+(2*odd_hi+zero_hi)/4
    lower=F((lo*10**11).__floor__(),10**11)
    upper=F((hi*10**11).__ceil__(),10**11)
    assert lower>F(29624503427,10**11)
    scale=10**10
    low_k=isqrt((scale**2*4*logrange(1/upper)[0]/logrange(F(2))[1]).__floor__())
    hi_k=1+isqrt((scale**2*4*logrange(1/lower)[1]/logrange(F(2))[0]).__floor__())
    print("lower-corner removal in doubled chart: [",lo_n,"/",unit,",",hi_n,"/",unit,"]")
    print("positive-trim physical area:",int(lower*10**11),"< 10^11 * theta <",int(upper*10**11))
    print("integer lower-bound coefficient:",low_k,"< 10^10 * coefficient <",hi_k)
    assert (1+20_000_000_000*e)*(C-F(1,2))/C>F(5,2)
    print("perspective exponent 20,000,000,000 amplifies every mixed ratio above 5/2")
    return lower,upper


if __name__=="__main__":
    bounds()
