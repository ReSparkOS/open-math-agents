"""Exact midpoint-tree checks for the arbitrary-height EHPS trim obstruction."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


LIMIT, L = F(1, 10000), F(1, 200)
PAIRS = {0: (3, 7), 3: (7, 9), 4: (0, 8), 5: (3, 7),
         7: (0, 4), 8: (7, 9), 9: (0, 8)}


def horizontal(j):
    return F(j, 10) if j else F(1)


def children(j, v, eta, delta):
    pair = PAIRS[j]
    if pair == (3, 7):
        u = max(3 * eta + delta, 2 * v + eta)
    elif pair == (7, 9):
        u = -eta
    else:
        u = F(0)
    return [(pair[0], u), (pair[1], 2 * v - u)]


def check_geometry():
    for j, (x, z) in PAIRS.items():
        assert (horizontal(x) + horizontal(z) - 2 * horizontal(j)).denominator == 1
        assert abs(horizontal(x) - horizontal(z)) >= F(1, 5)
    for eta, delta in product((F(0), LIMIT), repeat=2):
        a = 3 * eta + delta
        reach = 2 * L + a
        assert reach <= F(13, 1250)
        assert F(7, 6) + delta < F(6, 5) - eta - reach
        assert F(6, 5) + reach < F(17, 12)
        for j in PAIRS:
            x = horizontal(j) - eta
            y = F(6, 5) - horizontal(j)
            if j in (0, 7, 8, 9):
                assert F(1, 2) < x <= 1 - eta and 0 < y - reach
                if j != 7:
                    assert y + reach < F(1, 2)
            else:
                assert 0 < x <= F(1, 2) - eta
                assert F(1, 2) < y - reach and y + reach < 1
                if j != 3:
                    assert 2 * x + y - reach > F(3, 2) + delta
        # On each of these three v-intervals, both the right side 2|v|+a
        # and the two child offsets are affine in v, eta and delta. The
        # box-corner checks apply since each endpoint is affine in eta,delta.
        knot = (a - eta) / 2
        assert -L <= 0 <= knot <= L
        for v in (-L, F(0), knot, L):
            for j in PAIRS:
                two = children(j, v, eta, delta)
                assert sum(w for _, w in two) == 2 * v
                for i, w in two:
                    assert abs(w) <= 2 * abs(v) + a
                    if i == 7:
                        assert w <= -eta
                    if i == 3:
                        assert w >= 2 * eta + delta + eta
                if PAIRS[j] == (3, 7) and v > knot:
                    assert two[1][1] == -eta
                elif PAIRS[j] == (3, 7):
                    assert two[0][1] == a
                else:
                    assert abs(two[0][1]) <= a


def stopping_example(delta):
    eta, a = delta, 4 * delta
    k = 0
    while 2 ** (k + 1) <= L / (2 * a):
        k += 1
    assert k >= 2
    n = 2 ** (k - 1)
    paths = {(4, F(0)): 1}
    expectation = F(0)
    for step in range(n):
        following = defaultdict(int)
        expectation += F(sum(paths.values()), 2**step)
        for (j, v), count in paths.items():
            for i, w in children(j, v, eta, delta):
                if abs(w) <= L:
                    following[i, w] += count
        paths = following
    assert expectation >= F(n, 2) >= L / (16 * a)
    assert L / (800 * a) == 1 / (640000 * delta)
    return n


if __name__ == '__main__':
    assert __debug__, 'Run with assertions enabled.'
    check_geometry()
    depths = [stopping_example(F(1, q)) for q in (10000, 40000, 320000)]
    print('Seven midpoint geometries and piecewise-affine wall inequalities pass.')
    print('Exact path expectation checks at stopping depths:', *depths)
