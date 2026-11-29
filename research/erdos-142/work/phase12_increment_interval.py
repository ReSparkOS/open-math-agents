"""Exact checks of the weighted interval example and the golden-ratio flatness cost."""
from fractions import Fraction as Q
from math import isqrt


def positive(u,v):
    """Sign of u+v*sqrt(5), without floating point."""
    if u*v >= 0:
        return (u >= 0 and v >= 0 and (u or v))
    if u > 0:
        return u*u > 5*v*v
    return 5*v*v > u*u


def upper_length(n,w):
    num,den = w.numerator,w.denominator
    best = (1,1)
    for d in range(1,n):
        floor = (isqrt(5*d*d)-d)//2
        nearest = floor+int(bool(positive(-d-2*floor-1,d)))
        u,v = -d-2*nearest,d
        if not positive(u,v):
            u,v = -u,-v
        # 2*||d theta|| = u+v*sqrt(5). Largest allowed number of steps.
        lo,hi = 0,(n-1)//d+1
        while hi-lo > 1:
            k = (lo+hi)//2
            if not positive(den*k*u-2*num,den*k*v):
                lo=k
            else:
                hi=k
        best = max(best,(lo+1,d))
    assert (best[0]-1)**2 <= 3*w*(n-1)
    return best


def weighted_example():
    A = {0,3,7,8,18,21,25,26,37,38,54,57,61,62,72,75,79,80}
    n = 81
    for j in range(3):
        assert not any(2*y-x in A for x in A for y in A if x<y)
        k = len(A)
        freq = [sum(x%3==s for x in A) for s in range(3)]
        top = max(range(3),key=freq.__getitem__)
        weight=lambda x: 4 if x%3==top else 1
        density=Q(k,n)
        weighted=Q(sum(map(weight,A)),sum(map(weight,range(n))))
        nextA={x//3 for x in A if x%3==top}
        after=Q(len(nextA),n//3)
        assert after>=weighted>=density
        print(f'N={n}, density={density}, Fourier-square density={weighted}, '
              f'ordinary step 3 residue={top} density={after}')
        A,n=nextA,n//3


if __name__=='__main__':
    weighted_example()
    for N,w in [(1000,Q(1,8)),(10000,Q(1,16)),(40000,Q(1,64))]:
        L,d=upper_length(N,w)
        print(f'golden frequency N={N} width={w}: longest progression={L}, difference={d}')
