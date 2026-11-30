"""Exact finite checks for the digit-pair period density increment."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def assert_cap(values):
    for x, z in combinations(sorted(values), 2):
        assert (x + z) % 2 or (x + z) // 2 not in values


def check_plane():
    points = set(product(range(3), repeat=2))
    ratios = []
    for mask in range(1, 2**9 - 1):
        subset = {p for i, p in enumerate(sorted(points)) if mask >> i & 1}
        dh = sum(((x + 1) % 3, y) not in subset for x, y in subset)
        dk = sum((x, (y + 1) % 3) not in subset for x, y in subset)
        ratios.append(Fraction(dh + dk, len(subset)))
    assert min(ratios) == Fraction(1, 4)
    print("Nonempty proper masks checked:", len(ratios), "minimum boundary/size:", min(ratios))

    plane_cap = {p for p in product(range(3), repeat=3) if sum(p) % 3 == 0}
    plane_cap.remove((1, 1, 1))
    integers = {x + 9 * y + 81 * z for x, y, z in plane_cap}
    assert_cap(integers)
    for shift in [(1, -1, 0), (0, 1, -1)]:
        missed = sum(tuple((x + h) % 3 for x, h in zip(p, shift)) not in plane_cap
                     for p in plane_cap)
        assert missed == 1
    print("Sharp ordinary cap, one missing neighbor in each direction:", sorted(integers))


def move(value, pair):
    place = 9**pair
    x, y = value // place % 3, value // (3 * place) % 3
    return value + (((x + 1) % 3 - x) + 3 * ((y - 1) % 3 - y)) * place


def product_example():
    r = 5
    total_pairs = 7
    rng = Random(142)
    digits = (0, 5, 7)
    cap = {sum(x * 9**j for j, x in enumerate(row))
           for row in product(digits, repeat=total_pairs) if rng.randrange(100) >= 11}
    assert_cap(cap)
    size = len(cap)
    defects = []
    tilt_to_m = Fraction(1)
    for j in range(r):
        defect = sum(move(x, j) not in cap for x in cap)
        aligned = sum((x // 9**j % 3 + x // (3 * 9**j) % 3) % 3 == 2 for x in cap)
        assert aligned <= 2 * defect
        assert 6 * defect < size
        count = 2 * defect
        tilt_to_m *= Fraction(3 * count, size)**count
        tilt_to_m *= Fraction(3 * (size - count), 2 * size)**(size - count)
        defects.append(defect)
    ambient = 9**total_pairs
    step = 9**r
    length = ambient // step
    fibres = Counter(x % step for x in cap)
    start, occupied = min(fibres.items(), key=lambda item: (-item[1], item[0]))
    assert sum(start + j * step in cap for j in range(length)) == occupied
    gain = Fraction(occupied * ambient, length * size)
    assert gain**size >= tilt_to_m > 1
    assert 2 * sum(defects) >= size
    print("Punctured cap size/ambient:", size, "/", ambient)
    print("Five defect counts:", defects, "sum of doubled error fractions:", Fraction(2 * sum(defects), size))
    print("Ordinary progression (start, step, length, occupied):", (start, step, length, occupied))
    print("Density gain:", gain, "weighted product bound verified by exact rational powers")


if __name__ == "__main__":
    check_plane()
    product_example()
