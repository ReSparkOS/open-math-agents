"""Exact checks for the binary exponent and general characteristic-function bound."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial


def small_log(x):
    """Rational interval for log(x), 1 <= x <= 2."""
    z = (x-1)/(x+1)
    n = 23
    lo = 2*sum((z**(2*j+1))/(2*j+1) for j in range(n))
    return lo, lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))


@cache
def logn(n):
    p = n.bit_length()-1
    lo, hi = small_log(Q(n, 2**p))
    l2, h2 = small_log(Q(2))
    return lo+p*l2, hi+p*h2


def entropy(counts):
    size = sum(counts)
    lo, hi = logn(size)
    for c in counts:
        if c:
            l, h = logn(c)
            lo -= Q(c, size)*h
            hi -= Q(c, size)*l
    return lo, hi


def numerical_fences():
    l2, h2 = logn(2)
    l3, h3 = logn(3)
    lam = (2*(l3-h2)/h3, 2*(h3-l2)/l3)
    rho = (3/(1+lam[1]), 3/(1+lam[0]))
    assert 1 < 2*lam[0] and lam[1] < 1
    assert Q(172598245, 10**8) < rho[0] <= rho[1] < Q(172598246, 10**8)
    assert 9*logn(16)[0] > 10*h3+11
    assert Q(15, 16) < Q(31, 32)**2
    assert 1/(Q(64)*(1-Q(31, 32))) == Q(1, 2)
    assert Q(31, 32) > Q(1, 4)+Q(1, 64)
    assert 2*Q(1,128)**2 == Q(1,8192)
    count = 0
    for m in range(2, 25):
        for a in range(m+1):
            for b in range(m-a+1):
                c = m-a-b
                if max(a, b, c) == m or a == b == c:
                    continue   # explicit equality cases in the proof
                h = entropy((a,b,c))
                marg_lower = sum(entropy((v,m-v))[0] for v in (a,b,c))
                assert (1+lam[1])*h[1] < marg_lower
                count += 1
    print("rho in (1.72598245, 1.72598246); strict non-extremal empirical tests:", count)
    print("Pinsker, characteristic threshold and rare-pair fences verified exactly")


def examples():
    for d in (3, 6, 9):
        small = {sum(v<<i for i, v in enumerate(w)) for w in product((0,1), repeat=d) if sum(w)==d//3}
        large = {sum(v<<i for i, v in enumerate(w)) for w in product((0,1), repeat=d) if sum(w)==2*d//3}
        # Each true vector sum is a disjoint union, checked directly.
        edges = sum((x&y)==0 and (x|y) in large for x in small for y in small)
        assert len(small)==len(large)==comb(d,d//3)
        assert edges==factorial(d)//factorial(d//3)**3
        print("dimension", d, "sites per role", len(small), "vector sums", edges)


if __name__ == "__main__":
    numerical_fences()
    examples()
