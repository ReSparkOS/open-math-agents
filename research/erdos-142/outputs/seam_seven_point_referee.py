"""Exact seven-point certificate. Run with standard Python from any directory."""
import re
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OFFSETS = [(0, 0), (2, -8), (4, 2), (6, -6), (7, -1), (10, -4), (11, 1)]
ENDPOINTS = [(4, 6), (0, 2), (1, 3), (1, 5), (2, 5), (0, 1), (0, 2)]
WEIGHTS = [2, 2, 2, 1, 1, 1, 1]
SOURCES = [('outer', 0), ('inner', 6), ('inner', 2), ('inner', 3),
           ('inner', 4), ('outer', 2)]
XL, XR = F(255, 1000), F(269, 1000)
YL, YR = F(5001, 10000), F(504, 1000)


def read_trapezoids(filename):
    src = (ROOT / filename).read_text(encoding='utf8')
    section = src.split('def cells :', 1)[1].split(']', 1)[0]
    return [tuple(map(F, re.findall(r'\(([-\d/]+)\)', line)))
            for line in section.splitlines() if '.mk ' in line]


def verify():
    tables = {'inner': read_trapezoids('HorizonCornerBase.lean'),
              'outer': read_trapezoids('SeamPoleMass.lean')}
    balance = [0] * len(OFFSETS)
    cost = F(0)
    for center, ((left, right), weight) in enumerate(zip(ENDPOINTS, WEIGHTS)):
        a, m, b = (OFFSETS[i] for i in (left, center, right))
        assert all((x + z - 2*y) % 18 == 0 for x, y, z in zip(a, m, b))
        cost += weight * F(sum((x-z)**2 for x, z in zip(a, b)), 18**2)
        balance[left] += weight
        balance[right] += weight
        balance[center] -= 2*weight
    assert balance == [0]*7 and cost == F(10, 9)
    # Linear inequalities attain their minima at corners of the rectangle.
    for (dx, dy), (source, index) in zip(OFFSETS[1:], SOURCES):
        l, r, a, b, c, d = tables[source][index]
        for qx, qy in product((XL, XR), (YL, YR)):
            x, y = qx + F(dx, 18), qy + F(dy, 18)
            assert l < x < r and a*x+b < y < c*x+d
            if source == 'inner':
                assert F(13, 50)*(x-F(191, 300)) < y
    intervals = sorted((XL+F(dx, 18), XR+F(dx, 18)) for dx, _ in OFFSETS[1:])
    assert all(r < l for (_, r), (l, _) in zip(intervals, intervals[1:]))
    assert all((dy-5*dx) % 18 == 0 for dx, dy in OFFSETS)
    print('height coefficients:', balance, 'weighted chord cost:', cost)
    print('six retained translates, disjoint horizontal projections')
    print('physical patch area:', (XR-XL)*(YR-YL))


if __name__ == '__main__':
    verify()
