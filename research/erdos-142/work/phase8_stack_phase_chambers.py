"""All generic side-six phases of the quarter-translate EHPS stack, exactly.

Run with --json to emit a machine-readable table. A horizontal 6x6 mask uses
bit 6*i+j for index (i,j); masks are decimal integers. Polygon vertices and
representative phases are in fractional cell coordinates, each in [0,1].
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def polygon(planes):
    points = set()
    for (a, b, c), (d, e, f) in combinations(planes, 2):
        det = a * e - d * b
        if not det:
            continue
        x, y = F(c * e - f * b, det), F(a * f - d * c, det)
        if all(i * x + j * y >= h for i, j, h in planes):
            points.add((x, y))

    def lower(seq):
        hull = []
        for p in seq:
            while len(hull) > 1 and cross(hull[-2], hull[-1], p) <= 0:
                hull.pop()
            hull.append(p)
        return hull

    ordered = sorted(points)
    return lower(ordered)[:-1] + lower(reversed(ordered))[:-1]


def signed_tests(i, j, dx, sample, p):
    # Extend the physical-coordinate formula from the chamber interior to its
    # boundary using the same representative sheet, even at a wrap endpoint.
    wrap = ((i + sample[0]) / 6 + dx) // 1
    x = (i + p[0]) / 6 + dx - wrap
    y = (j + p[1]) / 6
    return (x, 1 - x, y, 1 - y, x - F(1, 2), y - F(1, 2),
            x + y - F(2, 3), x + y - F(7, 6), x + y - F(17, 12),
            2 * x + y - F(3, 2))


def masks(vertices, sample):
    result = []
    for dx in (F(0), F(1, 4)):
        mask = 0
        for i, j in product(range(6), repeat=2):
            sides = signed_tests(i, j, dx, sample, sample)
            corner = [signed_tests(i, j, dx, sample, v) for v in vertices]
            for mid, values in zip(sides, zip(*corner)):
                assert mid and all(mid * val >= 0 for val in values)
            assert min(sides[:4]) > 0
            a, b, s0, s1, s2, slant = sides[4:]
            low = a > 0 and s0 > 0 > s1
            high = s1 > 0 > s2 and (a > 0 > b or a < 0 < b and slant > 0)
            if low or high:
                mask |= 1 << (6 * i + j)
        result.append(mask)
    return tuple(result)


def chambers():
    result = []
    for i, j, k in product(range(2), range(4), range(3)):
        # i<2u<i+1, j<2(u+v)<j+1 and k<2u+v<k+1.
        planes = [(0, 1, 0), (0, -1, -1), (2, 0, i), (-2, 0, -1-i),
                  (2, 2, j), (-2, -2, -j-1), (2, 1, k), (-2, -1, -k-1)]
        vertices = polygon(planes)
        if len(vertices) < 3:
            continue
        area = sum((x * v - y * u for (x, y), (u, v) in
                    zip(vertices, vertices[1:] + vertices[:1])), F(0)) / 2
        assert area > 0
        sample = tuple(sum(c, F(0)) / len(vertices) for c in zip(*vertices))
        assert all(a * sample[0] + b * sample[1] > h for a, b, h in planes)
        pair = masks(vertices, sample)
        result.append(((i, j, k), area, sample, vertices, pair))
    assert sum(r[1] for r in result) == 1
    return result


def pair_capacity(pair):
    total = 0
    for i, j in product(range(3), repeat=2):
        fibre = sum(1 << (6 * (i + 3 * a) + j + 3 * b) for a, b in product(range(2), repeat=2))
        total += max((m & fibre).bit_count() for m in pair)
    return total


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    rows = chambers()
    assert sum(area * pair_capacity(pair) / 72 for _, area, _, _, pair in rows) == F(49, 288)
    if args.json:
        print(json.dumps([dict(chamber=list(label), area=str(area), sample=list(map(str, sample)),
                               vertices=[list(map(str, p)) for p in vertices], masks=list(pair),
                               pair_capacity=pair_capacity(pair))
                          for label, area, sample, vertices, pair in rows], separators=(',', ':')))
    else:
        for label, area, sample, _, pair in rows:
            print(''.join(map(str, label)), area, *sample, *pair, pair_capacity(pair))
