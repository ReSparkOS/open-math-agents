"""Exact checks for the single-polynomial obstruction and the two EHPS branches."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def ehps_branch(x, right, shift):
    a, b = x
    return 86400*(a+b)**2 + 6*(a-F(right,2))**2 + right*shift


def lift_identities(shift):
    # Evaluations on three abscissas per coordinate determine a quadratic.
    values = (F(0), F(1,3), F(2,3))
    result = []
    for i,j in combinations(product((0,1),repeat=2), 2):
        def evaluate(u, tag):
            x = tuple(value+F(offset,2) for value,offset in zip(u,tag))
            return ehps_branch(x,tag[0],shift)
        if all(evaluate(u,i)==evaluate(u,j) for u in product(values,repeat=2)):
            result.append((i,j))
    return result


def check_sharp_cube(q):
    # Include all cube boundary points. The centered square ties its endpoints.
    m = q//2
    heights = {(a,b):(2*a-m)**2+(2*b-m)**2
               for a,b in product(range(m+1),repeat=2)}
    for (a,b), hx in heights.items():
        for (j,k), hy in heights.items():
            z = ((2*j-a)%q,(2*k-b)%q)
            if z in heights:
                assert hx + heights[z] - 2*hy >= (a-z[0])**2 + (b-z[1])**2
    return len(heights)


if __name__ == '__main__':
    assert lift_identities(F(0)) == [((0,1),(1,0))]
    for shift in (F(1), F(-1,10**9)):
        assert lift_identities(shift) == []
    assert F(4063,14400)-F(1,4) == F(463,14400)
    assert (F(7,24)-F(1,4))*2/comb(4,2) == F(1,72)
    for a,b in product(range(3),repeat=2):
        assert 4*(a+b)**2+6*a*a-2*a*a-2*b*b == 2*(2*a+b)**2
    for side in (6,10,18):
        assert check_sharp_cube(side)==(side//2+1)**2
    print("Unperturbed lift match (0,1) to (1,0); no perturbed matches.")
    print("Area drop at least 463/14400; planar degree slope 1/72.")
    print("Closed half-cube witnesses verified on sides 6, 10 and 18.")
