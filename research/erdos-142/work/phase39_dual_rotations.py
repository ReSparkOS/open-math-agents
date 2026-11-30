"""Check a tagged cyclic rotation and all its ternary linear phases exactly."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def digit_vector(x, n):
    return tuple(x // 3**i % 3 for i in range(n))


def check_cap(points):
    for a, b in combinations(points, 2):
        assert (a + b) % 2 or (a + b) // 2 not in points


def check():
    k, s = 2, 3
    n = k + s + 2
    q = 3**(k + 1)
    cap = {0, 1, 3, 4}
    check_cap(cap)
    tags = sorted(sum(bit * 3**j for j, bit in enumerate(row))
                  for row in product((0, 1), repeat=s))
    rng = Random(142)
    shifts = [rng.randrange(q) for _ in tags]
    sites = {3 * q * b + (a + t) % q for b, t in zip(tags, shifts) for a in cap}
    assert max(sites) < 3**n
    assert len(sites) == 2**s * len(cap)
    check_cap(sites)
    assert Fraction(len(sites), 3**n) == Fraction(len(cap), 9 * 3**k) * Fraction(2, 3)**s
    vectors = [digit_vector(x, n) for x in sites]
    histogram = {}
    worst = 0
    tested = 0
    for form in product(range(3), repeat=n):
        if not any(form[:k+1]):
            continue
        counts = [0, 0, 0]
        for v in vectors:
            counts[sum(a * b for a, b in zip(form, v)) % 3] += 1
        assert sum(counts) == len(sites)
        peak = max(abs(3 * count - len(sites)) for count in counts)
        histogram[peak] = histogram.get(peak, 0) + 1
        worst = max(worst, peak)
        tested += 1
    assert tested == 3**n - 3**(s+1)
    peak_error = Fraction(worst, 3 * len(sites))
    assert peak_error < Fraction(1, k)
    print("Input and tags:", sorted(cap), tags)
    print("Cyclic rotations:", shifts)
    print("Ordinary cap density:", Fraction(len(sites), 3**n))
    print("Linear forms:", tested, "phase probabilities tested:", 3 * tested)
    print("Worst absolute phase discrepancy:", peak_error)
    print("Integer discrepancy numerator histogram:", sorted(histogram.items()))


if __name__ == "__main__":
    check()
