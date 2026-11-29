"""Exact tests for the planar EHPS tile and the 3D local curvature identity.

Run from this folder with Python 3. The clipping routine is in phase3_orbit_local.
"""
from fractions import Fraction as F
from itertools import product

from phase3_orbit_local import clip


def polygon_area(half_planes):
    polygon = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    for a, b, c in half_planes:
        polygon = clip(polygon, a, b, c)
    return sum((x*v-y*u for (x,y),(u,v) in zip(polygon, polygon[1:]+polygon[:1])), F(0))/2


def tile_area(eps):
    half = F(1, 2)
    upper_band = [(1, 1, F(7, 6)+eps), (-1, -1, -F(17, 12))]
    first = [(1, 0, half), (1, 1, F(2, 3)), (-1, -1, -F(7, 6))]
    second = [(1, 0, half), (0, -1, -half)] + upper_band
    third = [(-1, 0, -half), (0, 1, half), (2, 1, F(3, 2)+eps)] + upper_band
    return sum(polygon_area(region) for region in (first, second, third))


def check_grid(q, inverse_eps):
    # Sample cell centres. All physical coordinates use denominator 2q.
    d = 2*q
    e = inverse_eps
    heights = {}
    for i, j in product(range(q), repeat=2):
        a, b = 2*i+1, 2*j+1
        s = a+b
        low = a >= q and 3*s > 2*d and 6*s <= 7*d
        high = 6*e*s >= (7*e+6)*d and 12*s <= 17*d
        right = a >= q and b < q
        left = a < q <= b and 2*e*(2*a+b) >= (3*e+2)*d
        if low or (high and (right or left)):
            heights[i,j] = 24*e**2*s**2 + 6*(a % q)**2
    rows = torsion = 0
    for (i,j), hy in heights.items():
        for (k,l), hx in heights.items():
            z = ((2*i-k) % q, (2*j-l) % q)
            if z not in heights:
                continue
            cost = 4*((k-z[0])**2+(l-z[1])**2)
            assert hx+heights[z]-2*hy >= cost, ((k,l), (i,j), z)
            rows += 1
            torsion += z == (k,l) and z != (i,j)
    return len(heights), rows, torsion


if __name__ == "__main__":
    for i in range(31):
        eps = F(i, 180)
        assert tile_area(eps) == F(7,24) - F(7,12)*eps + F(3,4)*eps**2
    print("area at epsilon=1/60:", tile_area(F(1,60)))
    for q in (23, 24):
        print("q, size, ordered rows, nontrivial repeated-endpoint rows:", q, *check_grid(q, 60))
    for a, b, c in product(range(-6, 7), repeat=3):
        s, t = a+b+c, a+b
        residual = 6*s*s + 8*(a*a+b*b) - 2*(a*a+b*b+c*c)
        assert residual == (2*s+t)**2 + 3*(a-b)**2
    print("local curvature identity agrees on [-6,6]^3")
