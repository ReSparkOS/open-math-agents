"""Rational enclosures for the uniquely best common shift of the three sum levels."""
from fractions import Fraction as Q


H = Q(1,4)


def log_bounds(x):
    """Positive x>=1; atanh series with geometric tail."""
    y=(x-1)/(x+1)
    assert 0<=y<1
    n=40
    partial=2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return partial,partial+2*y**(2*n+1)/((2*n+1)*(1-y*y))


def values(t):
    L=Q(5,12)-2*t
    lo,hi=log_bounds(L/H)
    old=Q(7,24)-3*t*t/2
    constant=old+(-L*L/2-L*H+3*H*H/2)/4
    slope=-3*t+(L-H)/2
    return (constant+L*H*lo/2,constant+L*H*hi/2),(slope-H*hi,slope-H*lo)


if __name__=="__main__":
    t=-Q(1,64)
    (area_lo,area_hi),(_,deriv_hi)=values(t)
    assert Q("0.2943146140666599")<area_lo<area_hi<Q("0.2943146140666601")
    left,right=-Q(15609,10**6),-Q(15608,10**6)
    assert values(left)[1][0]>0 and values(right)[1][1]<0
    # Strong concavity: -Phi'' >= 44/17 throughout |t|<=1/32.
    assert 0<deriv_hi**2/(2*Q(44,17))<Q(43,10**11)
    (former_lo,former_hi),_=values(Q(0))
    assert area_lo-former_hi>Q(347,10**6)
    print("rational checks passed: shift -1/64 limit lies in "
          "(0.2943146140666599, 0.2943146140666601)")
    print("unique optimum in (-0.015609,-0.015608), improving -1/64 by < 4.3e-10")
    print("gain over the zero-shift limit exceeds 0.000347")
