"""Exact checks of the exponential-tilt kernel and restricted-support moments."""
from fractions import Fraction as F
from itertools import product
from math import prod


def one_coordinate_kernel(u, x, y):
    return 1 + u*(2 if x==y else -1)


def all_pairs_check():
    # Write exp(lambda * (chi+1)) = a^{1_{x=y}}, a=exp(3lambda).
    # A scalar normalization removes the +1. Choose rational u,v and hence a.
    u, v = F(1,4), F(1,5)
    rho = u*v
    a = (1+2*rho)/(1-rho)
    for x,y in product(range(3), repeat=2):
        joint = sum(one_coordinate_kernel(u,x,z)*one_coordinate_kernel(v,z,y)
                    for z in range(3))/3
        assert joint == a**int(x==y)/((a+2)/3)
    group = list(product(range(3),repeat=2))
    families = [group, group[::2], group[1::3], [group[0]]]
    for left,right in product(families,repeat=2):
        direct = sum(a**sum(xi==yi for xi,yi in zip(x,y))
                     for x in left for y in right)/(len(left)*len(right)*((a+2)/3)**2)
        def smooth(points, z, p):
            return sum(prod(one_coordinate_kernel(p,xi,zi) for xi,zi in zip(x,z))
                       for x in points)/len(points)
        split = sum(smooth(left,z,u)*smooth(right,z,v) for z in group)/len(group)
        assert split == direct


def restricted_support():
    s, d, r = F(1,5), 6, 2
    values = [(1+2*s*s)**r*prod(1+s*s*(2 if xi==0 else -1) for xi in x)
              for x in product(range(3),repeat=d-r)]
    mean = sum(values)/len(values)
    second = sum(a*a for a in values)/len(values)
    assert mean == (1+2*s*s)**r
    assert second/mean**2 == (1+2*s**4)**(d-r)
    # At m=100,000 use binomial lower bounds for the peak and geometric-series
    # upper bounds for the relative variance, staying in small exact rationals.
    m = 100000
    s = F(1,m)
    r = m*m//4
    term = 2*s*s
    peak_lower = 1+r*term+F(r*(r-1),2)*term**2
    threshold = F(127,128)*F(3,2)
    relative_var_upper = F(2,m-2)
    failure = relative_var_upper/(1-threshold/peak_lower)**2
    assert threshold < peak_lower and failure < F(1,128)
    print("weighted restricted support failure below 1/128 at m =",m)


if __name__ == "__main__":
    all_pairs_check()
    restricted_support()
    print("exact noise composition, tilted probabilities and relative variance agree")
