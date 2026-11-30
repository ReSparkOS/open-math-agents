"""Exact limiting area via vertical integration and rational logarithm enclosures."""
from fractions import Fraction as Q
from math import isqrt


def log_bounds(x):
    assert x >= 1
    y = (x-1)/(x+1)
    terms = 110
    # log(x)=2 atanh(y); remaining denominators are all at least 2N+1.
    power = y
    lower = Q(0)
    for i in range(terms):
        lower += 2*power/(2*i+1)
        power *= y*y
    return lower, lower+2*power/((2*terms+1)*(1-y*y))


def grid_interval(lo, hi, digits):
    scale = 10**digits
    return Q((lo*scale).__floor__(), scale), Q((hi*scale).__ceil__(), scale)


def decimal(q, digits):
    scale = 10**digits
    v = q*scale
    assert v.denominator == 1
    return f"{v.numerator//scale}.{v.numerator%scale:0{digits}d}"


def enclosure():
    d, L, v = Q(17,56), Q(49,80), Q(107,1120)
    A, B, c = Q(3,4)-d/2, Q(5,4)-d/2, (3-L)/2
    h, T = L-d, B-1
    D, H = Q(1,2)-h, h+v
    K, e, u = (H-D)/2, L-Q(1,2), L-H
    left, right = e*D/(1-L), (h-D)/2
    assert 0 < left < right < K < e
    disc = (L-T-D+h-2*e)**2-8*e*D
    assert disc < 0
    assert 0 < T < T+v < u < 2*u < Q(1,2)
    assert h*(L-Q(2,5))/(L-Q(1,5)) > K and 2*(T+v) < Q(2,5)
    assert H*(L-Q(1,2))/(L-Q(1,4)) > K

    def primitive_roof(x):
        assert u<=x<=Q(1,2)
        # Four affine pieces: h, h+a-T, H, L-a.
        return h*T+(h+v/2)*v+H*(u-T-v)+(L-(x+u)/2)*(x-u)

    rational = (Q(1,4)-(A-Q(1,2))**2)/2+(c-1)/2
    rational += primitive_roof(Q(1,2))/2+primitive_roof(2*u)/4
    rational -= (L/2-e)*(right-left)/2
    logs = [(L*D/8,(D+2*right)/(D+2*left))]
    for p,q,r,s in ((0,2*T,h,0),(2*T,2*(T+v),h-T,Q(1,2)),(2*(T+v),2*u,H,0)):
        rational -= (2*(r+s*L)*(q-p)+s*(q*q-p*p))/4
        logs.append((L*(r+2*s*L)/2,(L-Q(p)/2)/(L-Q(q)/2)))
    lo = hi = rational
    for coeff, arg in logs:
        x, y = log_bounds(arg)
        lo += coeff*x
        hi += coeff*y
    lo, hi = grid_interval(lo,hi,39)
    ln2lo, ln2hi = log_bounds(Q(2))
    sq_lo = 4*log_bounds(1/hi)[0]/ln2hi
    sq_hi = 4*log_bounds(1/lo)[1]/ln2lo
    scale = 10**35
    k = isqrt((sq_lo*scale**2).__floor__())
    top = isqrt((sq_hi*scale**2).__floor__())+1
    assert k*k < sq_lo*scale**2 and top*top > sq_hi*scale**2
    print(f"corner active only on n in ({left},{right}); high-corner discriminant {disc}")
    print("theta =", rational, "+", " + ".join(f"({q}) log({x})" for q,x in logs))
    print("theta enclosed:",decimal(lo,39),decimal(hi,39))
    print("coefficient enclosed:",decimal(Q(k,scale),35),decimal(Q(top,scale),35))
    return lo, hi


if __name__ == "__main__":
    enclosure()
