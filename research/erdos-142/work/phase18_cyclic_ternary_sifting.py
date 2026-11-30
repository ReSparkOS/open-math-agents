"""Exact finite controls for the cyclic ternary energy theorem. Standard Python."""
from fractions import Fraction
from itertools import product


COEFFICIENTS = (39389, 60127, 21904, -9258, -16579, -5158, 7406, 8871, 1192,
                -5556, -5051, 187, 3705, 2639, -444, -1853, -1022)
SCALE = 100000


def certify_majorant():
    # At x=k/D, the recurrence gives D^j T_j(x) as an integer.
    denominator = 8192
    degree = len(COEFFICIENTS) - 1
    powers = [denominator**j for j in range(degree + 1)]
    derivative_bound = sum(j*j*abs(c) for j, c in enumerate(COEFFICIENTS))
    smallest = None
    for k in range(-denominator, denominator + 1):
        last, current = 1, k
        value = COEFFICIENTS[0] * powers[degree]
        value += COEFFICIENTS[1] * current * powers[degree - 1]
        for j in range(2, degree + 1):
            last, current = current, 2*k*current - denominator**2*last
            value += COEFFICIENTS[j]*current*powers[degree-j]
        target = int(2*k >= denominator)
        margin = value - target*SCALE*powers[degree]
        smallest = margin if smallest is None else min(smallest, margin)
    # Nearest mesh point in either closed subinterval is within 1/(2D).
    # |T_j'| <= j^2 on [-1,1], including both endpoints by continuity.
    assert 2*denominator*smallest > derivative_bound*powers[degree]
    assert COEFFICIENTS[0] < 2*SCALE//5
    assert 3**100 < 2**159  # log_2(4/3)>41/100
    print("majorant degree", degree, "mean", Fraction(COEFFICIENTS[0], SCALE),
          "mesh nodes", 2*denominator+1, "derivative cap", Fraction(derivative_bound, SCALE))


def balanced_digits(value, n):
    digits = []
    for _ in range(n):
        digit = (value + 1) % 3 - 1
        digits.append(digit)
        value = (value - digit) // 3
    return digits


def compare_counts(n):
    order = 3**n
    points = [sum(bit*3**j for j, bit in enumerate(bits))
              for bits in product((0, 1), repeat=n)]
    counts = [0]*order
    for x in points:
        for y in points:
            counts[(x-y) % order] += 1
    successes = 0
    for t, count in enumerate(counts):
        digits = balanced_digits(t, n)
        zeros = digits.count(0)
        assert count == 2**zeros
        for j, digit in enumerate(digits, 1):
            period = 3**j
            residue = t % period
            assert (digit == 0) == (6*min(residue, period-residue) < period)
        successes += count*order >= len(points)**2
    assert sum(counts) == len(points)**2
    print("modulus", order, "occupied points", len(points), "shifts of normalized overlap >= 1", successes)


if __name__ == "__main__":
    certify_majorant()
    for n in range(1, 9):
        compare_counts(n)
