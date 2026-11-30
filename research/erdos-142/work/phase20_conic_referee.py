"""Exact enumeration of all real ellipses with at least five grid points."""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt
import argparse


def determinant4(rows):
    a, b, c, d = rows
    def minor(u, v, i, j):
        return u[i]*v[j] - u[j]*v[i]
    return (minor(a,b,0,1)*minor(c,d,2,3) - minor(a,b,0,2)*minor(c,d,1,3)
            + minor(a,b,0,3)*minor(c,d,1,2) + minor(a,b,1,2)*minor(c,d,0,3)
            - minor(a,b,1,3)*minor(c,d,0,2) + minor(a,b,2,3)*minor(c,d,0,1))


def through(points):
    x0, y0 = points[0]
    rows = []
    for x, y in points[1:]:
        u, v = x-x0, y-y0
        rows.append((u*u, u*v, v*v, u, v))
    kernel = []
    for j in range(5):
        kernel.append((-1)**j*determinant4([row[:j]+row[j+1:] for row in rows]))
    a,b,c,d,e = kernel
    if 4*a*c-b*b <= 0:
        return None
    # Convert from translated to original point coordinates.
    f = a*x0*x0 + b*x0*y0 + c*y0*y0 - d*x0 - e*y0
    d, e = d - 2*a*x0 - b*y0, e - 2*c*y0 - b*x0
    coeff = (a,b,c,d,e,f)
    scale = reduce(gcd, coeff) * (1 if a>0 else -1)
    return tuple(q//scale for q in coeff)


def ellipse_value(coeff, x, y):
    a,b,c,d,e,f = coeff
    return a*x*x+b*x*y+c*y*y+d*x+e*y+f


def norm_coordinates(coeff, x, y):
    a,b,c,d,e,f = coeff
    delta = 4*a*c-b*b
    u, v = delta*y+2*a*e-b*d, 2*a*x+b*y+d
    value = (2*a*e-b*d)**2 + delta*(d*d-4*a*f)
    assert u*u+delta*v*v-value == 4*a*delta*ellipse_value(coeff,x,y)
    return u, v, value


def count_grid(side):
    grid = list(product(range(side), repeat=2))
    ellipses = set()
    histogram = Counter()
    for points in combinations(grid, 5):
        coeff = through(points)
        if coeff is None or coeff in ellipses:
            continue
        ellipses.add(coeff)
        pts = [p for p in grid if ellipse_value(coeff,*p)==0]
        assert set(points).issubset(pts)
        assert len({norm_coordinates(coeff,*p)[:2] for p in pts}) == len(pts)
        histogram[len(pts)] += 1
    maximum = max(histogram, default=0)
    assert maximum >= 5
    witness = min(c for c in ellipses if sum(ellipse_value(c,*p)==0 for p in grid)==maximum)
    print(f"{side} by {side}: maximum {maximum}, histogram {sorted(histogram.items())}, "
          f"witness {witness}", flush=True)


def check_norm_bound():
    # Counts all signed, ordered pairs for a finite independent set of d and M.
    for d in range(1, 71):
        counts = Counter(x*x+d*y*y for x in range(-24,25)
                         for y in range(-isqrt(600//d),isqrt(600//d)+1))
        for m in range(1,601):
            divisors = sum(m % k == 0 for k in range(1,isqrt(m)+1))*2-(isqrt(m)**2==m)
            assert counts[m] <= 8*divisors
    print("Norm multiplicity upper bound passed at 42,000 positive (d,M) pairs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", nargs="*", type=int, default=[4,5])
    args = parser.parse_args()
    check_norm_bound()
    for side in args.sides:
        count_grid(side)

