"""Rational certificates for finite-field bases and the exact prime rounding thresholds."""

from fractions import Fraction as F
from math import ceil, isqrt


def bracket(label, lo, hi, digits=16):
    scale = 10**digits
    a = isqrt(lo.numerator*scale**2//lo.denominator)
    b = isqrt(hi.numerator*scale**2//hi.denominator)+1
    assert F(a,scale)**2 < lo <= hi < F(b,scale)**2 and b==a+1
    print(f"{label}: {a}/{scale} < sqrt < {b}/{scale}")
    return F(a,scale),F(b,scale)


def prime(p):
    return p>=2 and all(p % d for d in range(2,isqrt(p)+1))


if __name__ == "__main__":
    u, n = F(1,4), 32
    log_lo = 2*sum(u**(2*j+1)/(2*j+1) for j in range(n))
    log_hi = log_lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))
    lo, hi = (F(77,288)+F(5,96)*v for v in (log_lo,log_hi))
    baseline, eight = F(7,24), F(6937277575883,23625000000000)
    new_left,new_right = bracket("critical",lo,hi)
    old_left,old_right = bracket("EHPS",baseline,baseline)
    rel_left,rel_right = bracket("critical/EHPS",lo/baseline,hi/baseline)
    assert new_left-old_right>F("0.0021251546759986")
    assert new_right-old_left<F("0.0021251546759990")
    assert 100*(rel_left-1)>F("0.39350218283305")
    assert 100*(rel_right-1)<F("0.39350218283308")
    assert (lo-baseline)*19**2 > F(17,24)
    assert (lo-eight)*56**2 > 1
    for p in range(3,56):
        if prime(p):
            b=ceil(lo*p*p)
            assert b==ceil(hi*p*p)
            assert (b>ceil(baseline*p*p)) == (p>=19)
            assert (b>ceil(eight*p*p)) == (p==29 or p>=37)
            print(f"p={p} EHPS={ceil(baseline*p*p)} eight={ceil(eight*p*p)} critical={b}")
