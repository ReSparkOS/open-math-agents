"""Exact finite checks for the middle-site type transfer, using only Python."""

from fractions import Fraction
from itertools import product
from math import comb


def plateau_rows(order):
    """Circle sampled at j/order. Multiply all heights by order squared."""
    assert order % 4 == 0
    support = range(1, order // 2)
    threshold = order // 4
    height = {x: max(0, x - threshold) ** 2 for x in support}
    rows = curved = zero = 0
    for middle in support:
        for step in range(order):
            left, right = (middle - step) % order, (middle + step) % order
            if left not in height or right not in height:
                continue
            rows += 1
            gap = height[left] + height[right] - 2 * height[middle]
            assert gap >= 0
            if middle > threshold:
                curved += 1
                assert gap >= min(step, order - step) ** 2
            elif gap == 0 and step != 0:
                zero += 1
    assert zero > 0
    return rows, curved, zero


def schedules():
    # For θ_flat=θ_curved=1/4 and β=(0,1/2), z=9 and z^β=(1,3).
    words = list(product(range(2), repeat=3))
    for mask in range(1, 1 << len(words)):
        chosen = [w for j,w in enumerate(words) if mask & (1 << j)]
        tilted_total = sum(3 ** sum(w) for w in chosen)
        guaranteed = len(chosen) * 3 ** min(map(sum, chosen))
        assert guaranteed <= tilted_total <= 4 ** 3
    print("Arbitrary word-family inequality: all 255 nonempty schedules pass at length 3.")
    for length in (8, 16, 32, 64):
        curved = 3 * length // 4
        tilted_atom = Fraction(comb(length, curved) * 3 ** curved, 4 ** length)
        assert tilted_atom == max(Fraction(comb(length, j) * 3 ** j, 4 ** length)
                                  for j in range(length + 1))
        print(f"Tilted type of length {length}: {curved} curved sites; "
              f"atom of the optimal law {tilted_atom}.")


def top_level(order):
    # Enumerate every map from Z/order to {hole,0,1,2}.
    tested = dense = 0
    for height in product((-1, 0, 1, 2), repeat=order):
        live = [x for x in range(order) if height[x] >= 0]
        if not live:
            continue
        if any(height[left] + height[(2*middle-left) % order] < 2 * height[middle]
               for middle in live for left in live if height[(2*middle-left) % order] >= 0):
            continue
        tested += 1
        if 2 * len(live) <= order:
            continue
        dense += 1
        high = [x for x in live if height[x] == max(height)]
        assert len(high) >= 2 * len(live) - order
        for middle in high:
            reflected = [x for x in live if height[(2*middle-x) % order] >= 0]
            assert len(reflected) >= 2 * len(live) - order
            assert all(x in high and (2*middle-x) % order in high for x in reflected)
    return tested, dense


if __name__ == "__main__":
    for m in (48, 72, 120):
        print(f"Flat-plus-quadratic circle at order {m}: "
              f"rows, curved-middle rows, proper flat-middle zero rows = {plateau_rows(m)}")
    schedules()
    for m in (3, 5, 7, 8):
        print(f"Top plateau at order {m}: weak profiles, dense weak profiles = {top_level(m)}")
