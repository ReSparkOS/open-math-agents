"""Exact finite referee for the dyadic selector-pair matching."""
from fractions import Fraction
from itertools import product
from random import Random


def selector(modulus, mask):
    half = modulus // 2
    return frozenset(i + ((mask >> i) & 1) * half for i in range(half))


def match(modulus, left, right):
    """Return one bijection whose sums run through a parity class."""
    if modulus == 2:
        return [(next(iter(left)), next(iter(right)))]
    half, quarter = modulus // 2, modulus // 4

    def starts(points):
        return {i % half: i for i in points if (i + quarter) % modulus in points}

    starts_left = starts(left)
    starts_right = starts(right)
    coarse = match(half, starts_left.keys(), starts_right.keys())
    return [((starts_left[x] + d) % modulus, (starts_right[y] + d) % modulus)
            for x, y in coarse for d in (0, quarter)]


def verify(modulus, left, right):
    pairs = match(modulus, left, right)
    assert len(pairs) == modulus // 2
    assert {x for x, _ in pairs} == left and {y for _, y in pairs} == right
    sums = {(x+y) % modulus for x, y in pairs}
    assert sums == set(range(min(sums), modulus, 2))
    assert min(sums) in (0, 1)


if __name__ == "__main__":
    for q in (2, 4, 8, 16):
        selectors = [selector(q, mask) for mask in range(1 << (q // 2))]
        for a, b in product(selectors, repeat=2):
            verify(q, a, b)
        print(f"Z/{q}: verified all {len(selectors)**2} ordered selector pairs")
    rng = Random(14220)
    for q in (32, 64, 128, 256, 512, 1024):
        for _ in range(100):
            verify(q, *(selector(q, rng.getrandbits(q//2)) for _ in range(2)))
        print(f"Z/{q}: verified 100 deterministic samples")
    lower = Fraction("0.2943146140666598")
    upper = Fraction("0.2943146140666602")
    assert Fraction("0.31933")**2 < 4*lower**3 < 4*upper**3 < Fraction("0.31934")**2
    print("0.31933 < 2 theta^(3/2) < 0.31934 for the shifted planar theta")
