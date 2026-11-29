"""Exact negative-square limits for the original affine marginal reserves."""

from fractions import Fraction as F
from math import ceil, comb


def product(first, second):
    out = [F(0)] * (len(first) + len(second) - 1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            out[i + j] += x * y
    return out


def example(m, d, labels):
    assert len(labels) == len(set(labels)) and len(labels) > 0
    assert all((x + z) % 2 or (x + z) // 2 not in labels
               for x in labels for z in labels if x < z)
    K = d * m * (3*m)**d
    assert all(0 <= x < K for x in labels)
    q = 2*K - 1
    p = F(len(labels), 2*q)
    a = F(1, 3*m)
    delta = F(d*m, 2*q) * p
    W = delta / a**d

    Q = product([-p, 1], [-a, 1])
    P = product([0, 1], Q)
    expected = -delta * (1-p)**2 * (1-a)**2 / 2
    N = ceil(6000 / delta)
    for poly, fixed in [(P, 0), (Q, 1)]:
        square = product(poly, poly)
        assert len(square) - 1 + fixed <= d
        assert sum(map(abs, square)) == (1+p)**2 * (1+a)**2 <= 4
        for old in [False, True]:
            value = F(0)
            for j, coefficient in enumerate(square):
                order = j + fixed
                moment = ((p**order + W * a**order - old*delta)/2
                          if order else F(1))
                value += coefficient * moment
            assert value == (expected if old else 0)
    assert W <= p/2 and comb(6, 2) + 3*comb(6, 3) == 75
    assert expected + F(301, N) < 0
    print(f"m={m}, d={d}, |B|={len(labels)}: both original tests negative for N >= {N}")
    print("signed limit", expected, "; revised limits both 0")


if __name__ == "__main__":
    example(6, 6, [0, 1, 3, 4])
    example(7, 7, [0, 2, 6])
