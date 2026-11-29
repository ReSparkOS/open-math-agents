"""Exact arithmetic used in the order-three, slice and reflected-overlap tests."""
from fractions import Fraction as F


def phase(x,y,n):
    return (x+n*(y%1)**2)%1


def tent(s,p):
    s%=1
    return max(F(0),min(s,2*p-s))


def integral_linear(f,knots):
    return sum((b-a)*(f(a)+f(b))/2 for a,b in zip(knots,knots[1:]))


if __name__=='__main__':
    n=144
    p=F(1,3)
    assert [phase(F(1,6),F(j,3),n) for j in range(3)]==[F(1,6)]*3
    assert n>8*p*(1-p)/(F(1,2)-p)**2
    # The centered indicator has primitive oscillation p(1-p).
    upper=p+F(8,n)+2*p*(1-p)/8
    assert upper==F(4,9)<F(1,2)
    # Compute the triangular kernel's mean and primitive oscillation by
    # exact trapezoids. The knots include its crossings of the mean p².
    knots=[F(0),p*p,p,2*p-p*p,2*p,F(1)]
    mean=integral_linear(lambda s:tent(s,p),knots)
    oscillation=integral_linear(lambda s:max(F(0),tent(s,p)-mean),knots)
    assert mean==p*p and oscillation==p*p*(1-p)**2==F(4,81)
    k=16
    overlap=mean-mean*F(k,n)-4*oscillation/k
    limit=p-overlap/2
    assert overlap==F(7,81)
    assert limit==F(47,162)==F(7,24)-F(1,648)
    print('PASS. Three distinct order-three sites, all at phase 1/6.')
    print('Area',p,'slice bound',upper,'reflected-overlap lower bound',overlap)
    print('Admissible area inside the footprint at most',limit,'gap below 7/24',F(7,24)-limit)
