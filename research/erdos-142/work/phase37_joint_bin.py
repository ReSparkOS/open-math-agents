"""Exact common-bin constants in every odd dimension D=2n+1 tested below."""
from fractions import Fraction as F
from math import comb

def polynomial(n,alpha):
    # Integrate [t-v-alpha*v²]^n over 0<v<t/2, 0<t<1.
    result=F(0)
    for j in range(n+1):
        for k in range(n-j+1):
            result+=F(comb(n,j)*comb(n-j,k)*(-1)**k,
                      (n+j+2)*(2*j+k+1)*2**(2*j+k+1))*(-alpha)**j
    return result

def exact_bernstein(n,alpha):
    # v=t z/2. Write t-v-alpha*v²=t[(1-z)^2+3z(1-z)/2+(1/2-alpha*t/4)z²].
    # Positive Bernstein coefficients avoid cancellation prior to t integration.
    out=F(0)
    from math import factorial as fac
    for b in range(n+1):
        for c in range(n-b+1):
            a=n-b-c
            zpow=b+2*c
            zint=F(fac(zpow)*fac(2*a+b),fac(2*n+1))
            mul=F(fac(n),fac(a)*fac(b)*fac(c))*F(3,2)**b*zint/2
            tint=sum(F(comb(c,j),2**(c-j)*(n+j+2))*(-alpha/4)**j for j in range(c+1))
            out+=mul*tint
    return out

def limiting(n):
    return (1-F(1,2)**(n+1))/((n+1)*(n+2))

def main():
    for n in range(11):
        c=limiting(n)
        assert polynomial(n,F(0))==c
        for alpha in [F(1,64),F(1,8),F(1,2)]:
            p=polynomial(n,alpha)
            assert exact_bernstein(n,alpha)==p
            assert c*(1-alpha/2)**n<=p<=c
        if n in (0,1,2,8):
            print('D',2*n+1,'limit',c,'exact integral at alpha=1/64',polynomial(n,F(1,64)))
    assert polynomial(1,F(1,64))==F(1,8)-F(1,64*96)
    print('two independent rational expansions matched at 33 positive parameter pairs')
if __name__=='__main__':
    main()
