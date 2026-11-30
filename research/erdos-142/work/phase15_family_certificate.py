"""Exact critical-cut area, finite tile lower bound, and rational rank margins."""

from fractions import Fraction as F
from math import isqrt
from phase9_three_lift_certificate import polygon, area


L, h, d = F(5, 12), F(1, 4), F(1, 6)
cut = F(31, 24)
u, eta, eps, slack = F(1, 100000), F(1, 10**8), F(1, 10**9), F(1, 100000)
C = L+u


def old(c, trim):
    unit = [(1, 0, 0), (-1, 0, -1), (0, 1, 0), (0, -1, -1)]
    cells = [
        [(1, 0, F(1, 2)), (1, 1, F(2, 3)), (-1, -1, F(-7, 6))],
        [(1, 0, F(1, 2)), (0, -1, F(-1, 2)), (1, 1, F(7, 6)+trim)],
        [(-1, 0, F(-1, 2)), (0, 1, F(1, 2)), (1, 1, F(7, 6)+trim),
         (2, 1, F(3, 2)+trim)]]
    polygons = [polygon(unit+row+[(-1, -1, -c)]) for row in cells]
    return sum((area(vertices) for vertices in polygons if vertices), F(0))


def log_bounds(x, terms=42):
    assert x >= 1
    y = (x-1)/(x+1)
    low = sum(2*y**(2*i+1)/(2*i+1) for i in range(terms))
    rem = 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return low, low+rem


def rounded(x, scale, up=False):
    return F(-((-x*scale)//1) if up else (x*scale)//1, scale)


def sqrt_bound(x, scale, up=False):
    j = isqrt(x.numerator*scale**2//x.denominator)
    return F(j + int(up and j*j*x.denominator != x.numerator*scale**2), scale)


def constant_bounds():
    scale = 10**16
    logs = log_bounds(F(5, 3))
    theta = [rounded(F(77, 288)+F(5, 96)*v, scale, up) for v, up in zip(logs, [False, True])]
    ln2 = log_bounds(F(2))
    co = [2*sqrt_bound(log_bounds(1/theta[1])[0]/ln2[1], scale),
          2*sqrt_bound(log_bounds(1/theta[0])[1]/ln2[0], scale, True)]
    return theta, co


def finite_area(D=300000):
    # In each vertical column the threshold is decreasing and so is the ceiling.
    assert D % 6 == 0
    count = 0
    for i in range(D//3):
        left = F(i, D)
        right = F(i+1, D)
        threshold = max(eta,(1+slack)*h*(C-left)/(C-left/2))
        cap = min(h, L-right)
        count += max(0, D*cap//1 + (-D*threshold)//1)
    base = old(cut, eps) + ((L-eta)**2 - (L-h)**2)/4
    return base + F(count, 4*D**2)


def main():
    assert 2*cut-F(7,3) == h and 3-2*cut == L and L-h == d
    assert old(F(17,12), 0) == F(7,24)
    assert old(cut,0)+(L**2-d**2)/4 == F(7,24)
    # Old slices change width at 5/4. The trim pays the squared excess
    # for the smaller cuts that still satisfy the half-box condition.
    for c in [F(7,6), F(6,5), F(5,4), cut, F(4,3), F(17,12)]:
        length = 3-2*c
        extra = max(0, length-F(1,2))
        assert 4*old(c,0)+length**2-F(1,36)-extra**2 == 4*F(7,24)
    assert F(7,36)+F(3,32) == F(83,288) < F(7,24)
    assert u/C >= slack and (u/C)*2**20 > F(5,2)
    assert 100000*slack == 1  # twenty Bernoulli blocks, exponent two million
    theta, co = constant_bounds()
    value = finite_area()
    assert value > F(29396,100000)
    print("critical-cut limiting area enclosure:", theta)
    print("critical-cut limiting coefficient enclosure:", co)
    print("fixed positive-trim, finite-height area lower certificate:", value, float(value))


if __name__ == "__main__":
    main()
