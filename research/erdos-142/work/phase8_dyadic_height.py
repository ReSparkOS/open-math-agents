"""Exact checks for the dyadic-height separation and the rectangle example."""
from fractions import Fraction as F
from itertools import product


def check_tree(depth):
    b = F(1, 2 ** (depth + 5))
    radius = b / (8 * 4 ** (depth + 1))
    level = [5 * b / 4]
    centers = list(level)
    rows = 0
    for k in range(depth):
        d = b / 4 ** (k + 2)
        color = k % 2
        next_level = []
        for e in level:
            left, right = e - d, e + d
            x = left + F(1 - color, 4)
            z = right + F(1 - color, 4) + F(1, 2)
            assert 0 < x < z < 1 and z - x > F(1, 2)
            assert 1 - (z - x) > F(3, 8)
            for tag in (0, 1):
                y = e + F(color, 4) + F(tag, 2)
                assert (x + z - 2 * y).denominator == 1
                assert left**2 + right**2 - 2 * e**2 == 2 * d**2 > 0
                rows += 1
            next_level.extend((left, right))
        centers.extend(next_level)
        level = next_level
    centers.sort()
    assert b < centers[0] - radius and centers[-1] + radius < 3 * b / 2
    assert all(y - x >= 8 * radius for x, y in zip(centers, centers[1:]))
    assert len(centers) == 2 ** (depth + 1) - 1
    return rows


def check_rectangles():
    r = F(1, 48)
    origins = [F(0), 3 * r]
    mid_origins = sorted({(x + z) / 2 for x, z in product(origins, repeat=2)})
    translations = {(F(dx, 4) + F(tx, 2), F(dy, 4) + F(ty, 2))
                    for (dx, dy), (tx, ty) in product(product(range(2), repeat=2), repeat=2)
                    if (dx, dy) != (0, 0)}
    boxes = [(u + x, v, u + x + r, v + r)
             for u, v in translations for x in mid_origins]
    for i, (x, y, right, top) in enumerate(boxes):
        assert 0 <= x < right <= 1 and 0 <= y < top <= 1
        for x2, y2, right2, top2 in boxes[:i]:
            assert right <= x2 or right2 <= x or top <= y2 or top2 <= y
    forced = len(boxes) * r**2
    pointwise = len(translations) * len(origins) * r**2
    assert (F(1, 2) - 4 * r)**2 / 2 == F(25, 288)
    assert 34 * r**2 < F(25, 288)
    assert (forced, pointwise, forced - pointwise) == (F(1, 64), F(1, 96), F(1, 192))
    return forced, pointwise, forced - pointwise


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    cases = [check_tree(n) for n in range(1, 10)]
    print('depths 1 through 9, exact parent-midpoint rows checked:', sum(cases))
    print('expanded holes, pointwise holes, extra area:', *check_rectangles())
