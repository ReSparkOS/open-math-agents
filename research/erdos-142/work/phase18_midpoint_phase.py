"""Rational certificate for the signs of the two radix-45 midpoint moments."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

P = (0,1,3,12,13,15,19,20,22)
Q = (0,1,3,7,8,10,19,20,22)


def atan_bracket(x, terms):
    total = sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(terms))
    adjacent = total + (-1)**terms * x**(2*terms+1)/(2*terms+1)
    return min(total,adjacent), max(total,adjacent)


def sine_table():
    # Machin's identity and alternating arctangent remainders.
    alo, ahi = atan_bracket(F(1,5), 8)
    blo, bhi = atan_bracket(F(1,239), 4)
    lo, hi = 16*alo-4*bhi, 16*ahi-4*blo
    assert F(3) < lo < hi < F(22,7)
    pi = (hi+lo)/2
    table = {}
    for r in range(-22,23):
        x = 2*pi*r/45
        y = sum((-1)**k * x**(2*k+1)/factorial(2*k+1) for k in range(8))
        # This is also the Taylor polynomial through degree 16. The first
        # term bounds the remainder uniformly; the second bounds angle error.
        err = (F(22,7)**17)/factorial(17) + (hi-lo)/2
        table[r] = (y-err, y+err)
    return table


def check():
    table = sine_table()
    for name, digits, approx in [('P', P, (-745,-744)), ('Q', Q, (742,743))]:
        hist = Counter((x+y-2*z+22)%45-22 for x,y,z in product(digits,repeat=3))
        lo, hi = (sum(n*table[r][i] for r,n in hist.items())/len(digits)**3
                  for i in (0,1))
        assert F(approx[0],10000) < lo < hi < F(approx[1],10000)
        print(f"{name}: {approx[0]}/10000 < seed imaginary part < {approx[1]}/10000")

    tail = 1452*F(22,7)**2 / (45**4*(1-F(1,45**2)))
    assert tail < F(1,250)
    assert F(7,100)-F(1,250) > F(1,16)
    print("lower-digit error < 1/250; signed margin > 1/16")
    # Explicit cap symmetrization, serving as a scope check on a universal sign test.
    c = set(P)
    s = c | {4*23-x for x in c}
    assert s == {4*23-x for x in s}
    assert all(x == y or 2*y-x not in s for x,y in product(s,repeat=2))
    print("symmetry check: 18-point integer cap with identically real midpoint moment")


if __name__ == "__main__":
    check()

