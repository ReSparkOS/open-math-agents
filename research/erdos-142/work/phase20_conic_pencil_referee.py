"""Enumerate real ellipses containing at least five grid sites.

Run: python work/phase20_conic_pencil_referee.py 4 5 6
Uses only the Python standard library and exact integer arithmetic.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from math import comb, gcd


def line(first, second):
    """Coefficients of an affine line through two points."""
    x, y = first
    u, v = second
    return y-v, u-x, x*v-y*u


def evaluate(coefficients, point):
    a, b, c = coefficients
    x, y = point
    return a*x+b*y+c


def quadratic_part(first, second):
    """Coefficients of x², xy, y² in the product of two affine lines."""
    a, b, _ = first
    c, d, _ = second
    return a*c, a*d+b*c, b*d


def pencil_parameter(u, v):
    scale = gcd(u, v)
    if not scale:
        return None
    if u < 0 or (u == 0 and v < 0):
        scale = -scale
    return u//scale, v//scale


def counts_on_grid(side):
    sites = list(product(range(side), repeat=2))
    incidences = Counter()
    for a, b, c, d in combinations(sites, 4):
        ab, cd = line(a, b), line(c, d)
        if not all((evaluate(ab, c), evaluate(ab, d), evaluate(cd, a), evaluate(cd, b))):
            # Three collinear sites cannot belong to a positive-definite ellipse.
            continue
        ac, bd = line(a, c), line(b, d)
        # F=AB*CD and G=AC*BD span the conics through these four points.
        # Their only common affine zeros are the four base points.
        quad_f = quadratic_part(ab, cd)
        quad_g = quadratic_part(ac, bd)
        fibres = Counter()
        for site in sites:
            f = evaluate(ab, site)*evaluate(cd, site)
            g = evaluate(ac, site)*evaluate(bd, site)
            parameter = pencil_parameter(-g, f)
            if parameter is not None:
                fibres[parameter] += 1
        for (u, v), extra_sites in fibres.items():
            xx, xy, yy = (u*x+v*y for x,y in zip(quad_f, quad_g))
            if 4*xx*yy > xy*xy:
                incidences[4+extra_sites] += 1

    counts = {}
    for size, multiplicity in sorted(incidences.items()):
        # Each ellipse of this size occurs once for each of its four-point subsets.
        counts[size], remainder = divmod(multiplicity, comb(size, 4))
        assert remainder == 0
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", nargs="*", type=int, default=[4, 5, 6])
    args = parser.parse_args()
    for side in args.sides:
        if side <= 0:
            parser.error("grid sides must be positive")
        counts = counts_on_grid(side)
        print(f"{side} by {side}: ellipses by exact intersection size: {counts}", flush=True)
