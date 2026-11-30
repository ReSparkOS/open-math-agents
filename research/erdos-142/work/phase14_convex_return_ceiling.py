"""Exact constants for the convex-return ceiling at the 5/4 trim.

The section and optimality arguments are in the companion proof. This program
independently validates their algebra and encloses the limiting area/coefficient
by rational Taylor series; no floating-point decisions are used.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def ln_interval(x,terms=70):
    if x < 1:
        lo,hi=ln_interval(1/x,terms)
        return -hi,-lo
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    return lo,lo+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def verify():
    # Representative rational parameters, including K<2d and K>2d.
    for L,d,ell in [(F(1,2),F(1,6),F(1,12)),(F(5,12),F(1,6),F(0)),
                    (F(1,2),F(1,4),F(1,24)),(F(7,16),F(3,16),F(1,48))]:
        h=L-d; K=L-ell
        for i in range(1,100):
            a=L*i/100
            A=min(a/2,d)
            if a<min(2*d,K):
                H=h-(h-ell)*a/(2*K-a)
                assert (H-ell)/(K-a)==(h-ell)/(K-A)
                if a>=d:
                    assert L-a-H==(a-2*d)*(a-K)/(2*K-a)>0
            if 0<a<min(2*d,L):
                zero=h*a/(2*L-a); shifted=(h-ell)*a/(2*K-a)
                assert zero-shifted==ell*a*(2*d-a)/((2*L-a)*(2*K-a))
                assert 0<=zero-shifted<=ell*a/(2*L-a)
        # Verify reachable interval after three halving steps using each of
        # the two endpoint choices for each coordinate.
        for A in (F(0),d/2,d):
            left=right=A
            for j in range(1,5):
                left/=2;right=(L+right)/2
                assert left==A/2**j and right==L-(L-A)/2**j
    # At k=2,3,5 test the global affine-support representation, including b=0.
    L,ell=F(1,2),F(1,12);K=L-ell
    for k,a,n in product((2,3,5),[F(i,48) for i in range(25)],
                          [F(i,48) for i in range(17)]):
        if a+n>L:continue
        f=(n-ell)/(K-a) if n>ell else F(0)
        val=(n-ell)*f**(k-1)
        def support(z):
            return k*z**(k-1)*(n-ell)-(k-1)*z**k*(K-a)
        assert support(f)==val
        assert all(support(F(j,16))<=val for j in range(17))
    # Zero sheet = (5/96) ln(5/3) - 7/288. The five base pieces retain
    # eta=1/60000, eps=1/1,000,000 in the first total; both limits in the second.
    a,b=ln_interval(F(5,3))
    zero_lo,zero_hi=(F(5,96)*v-F(7,288) for v in (a,b))
    for base in (F(1312478625317,4500000000000),F(7,24)):
        scale=10**20
        il=int((base+zero_lo)*scale);ih=int((base+zero_hi)*scale)+1
        ln2lo,ln2hi=ln_interval(F(2))
        l0,_=ln_interval(F(scale,ih))
        _,l1=ln_interval(F(scale,il))
        def rt(v):return isqrt(v.numerator*scale**2//v.denominator)
        print("base",base,"area numerators",il,ih,"coefficient numerators",
              rt(4*l0/ln2hi),rt(4*l1/ln2lo)+1,"over",scale)
    assert ln_interval(F(2))[1]<F(3,4)


if __name__=="__main__":
    verify()
