"""Rational planar geometry and exact order-three tests for the nested-height stack."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from torus_polygons import area, rect, scale, source_regions, subtract


def check_planar_geometry():
    half = F(1, 2)
    for k in range(13):
        e = F(k, 72)
        t = source_regions(eps=e)
        assert area(t[0]) == F(7, 36)
        assert area(t[2]) == F(13, 288) - e / 4 + e**2 / 4
        assert not subtract(scale(t[2], 1, (half, -half)), t[1])
        holes = [rect()]
        for piece in t:
            for i, j in product(range(2), repeat=2):
                image = scale(piece, 2, (-i, -j))
                holes = [out for p in holes for out in subtract(p, image)]
        p = 1 - sum(map(area, holes))
        assert 4 * sum(map(area, t)) - p == 4 * area(t[2])
        if not e:
            assert len(holes) == 1
            assert set(holes[0]) == {(F(5, 6), F(1)), (F(1), F(5, 6)), (F(1), F(1))}
            assert p == F(71, 72)
            assert all(x >= half for x, _ in scale(t[2], 2, (0, -1)))
            assert (1 + 8 * area(t[2])) / 8 == F(49, 288)
    assert F(49, 288) - F(1, 1728) == F(293, 1728)


def in_tile(x, y):
    s = x + y
    low = x > F(1, 2) and F(2, 3) < s < F(7, 6)
    high = F(7, 6) < s < F(17, 12)
    return low or (high and (x > F(1, 2) > y or
                             x < F(1, 2) < y and 2 * x + y > F(3, 2)))


def full_assignments(u, v):
    out = []
    for i, j in product(range(3), repeat=2):
        planar = [(i + 3 * a, j + 3 * b) for a, b in product(range(2), repeat=2)]
        masks = [sum(1 << (6 * x + y) for x, y in planar
                     if in_tile(((x + u) / 6 + dx) % 1, (y + v) / 6))
                 for dx in (0, F(1, 4))]
        best = max(m.bit_count() for m in masks)
        out.append([(z, m) for z, m in enumerate(masks) if m.bit_count() == best])
    result = []
    for choices in product(*out):
        pair = tuple(sum(m for z, m in choices if z == side) for side in (0, 1))
        assert sum(m.bit_count() for m in pair) == 13
        result.append(pair)
    assert len(set(result)) == len(result) == 16
    return result


@lru_cache(None)
def complete_line(a, b, c):
    # Horizontal components of a 3-torsion step on the 6-grid are 0,2 or 4.
    for x, y in product(range(6), repeat=2):
        if not (a >> (6 * x + y) & 1):
            continue
        for dx, dy in product((0, 2, 4), repeat=2):
            q = 6 * ((x + dx) % 6) + (y + dy) % 6
            r = 6 * ((x - dx) % 6) + (y - dy) % 6
            if (b >> q & 1) and (c >> r & 1):
                return True
    return False


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    check_planar_geometry()
    # The phase cuts are half-integers for u and u+v, integers for v and
    # 2u+v. None meets the open triangle 0<u<1/2, 1-u<v<1.
    choices = full_assignments(F(1, 11), F(12, 13))
    for a, b, c in product(choices, repeat=3):
        # Vertical indices (0,2,4) or (1,3,5) have step 2 modulo 6.
        assert complete_line(a[0], c[0], b[1]) or complete_line(b[0], a[1], c[1])
    print('Exact double-fibre areas at 13 trims and limiting hole triangle verified.')
    print('Relaxed volume 49/288. All 4096 saturating choices fail on a phase triangle of area 1/8.')
    print('Specific translated stack upper bound: 293/1728.')
