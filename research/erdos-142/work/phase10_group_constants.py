"""Rational numerical certificates for finite-group consequences of a torus tile."""
from decimal import Decimal, localcontext
from fractions import Fraction as F


def exp_interval(x, degree=32):
    assert 0<x<degree+2
    term=F(1)
    lower=term
    for j in range(1,degree+1):
        term*=x/j
        lower+=term
    next_term=term*x/(degree+1)
    return lower,lower+next_term/(1-x/(degree+2))


def verify():
    assert __debug__
    theta=F(17164320660371,58500000000000)
    t=F(43,20)
    exp_lo,exp_hi=exp_interval(t)
    power_lo,power_hi=exp_interval(t/3)
    lo=power_lo*(1-1/exp_lo)/t
    hi=power_hi*(1-1/exp_hi)/t
    assert F(841434,10**6)<lo<hi<F(841435,10**6)
    assert 2**249*F(841435,10**6)**1000<1
    assert F(1411,1000)**2<8*F(249,1000)
    assert F(5416707,10**7)**2<theta<F(5416708,10**7)**2
    with localcontext() as ctx:
        ctx.prec=36
        d=lambda x:Decimal(x.numerator)/Decimal(x.denominator)
        print('Uniform finite-field base factor:',d(theta).sqrt())
        print('Density upper constant at t=43/20, enclosing interval:',d(lo),d(hi))
        print('Quadratic-transfer coefficient floor from same t:',2*((-2*d(hi).ln())/Decimal(2).ln()).sqrt())


if __name__=='__main__':
    verify()
