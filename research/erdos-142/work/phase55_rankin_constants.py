"""Exact rational leading-coefficient checks for the outer Rankin step. Stdlib only."""
from fractions import Fraction as F


def log_bounds(x, terms=32):
    """Bounds from 2*atanh((x-1)/(x+1)), for x >= 1."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


def certify(theta, lo, hi):
    n0, n1 = log_bounds(1 / theta)
    d0, d1 = log_bounds(F(2))
    cubic_lo, cubic_hi = 108 * n0 / d1, 108 * n1 / d0
    assert F(lo) ** 3 < cubic_lo <= cubic_hi < F(hi) ** 3
    assert F(hi) < F("5.94")
    print(f"theta={theta}: {lo} < coefficient < {hi} < 5.94")


if __name__ == "__main__":
    certify(F(7, 24), "5.7688141731546", "5.7688141731548")
    certify(F("0.2989257505675837"), "5.7301898606992", "5.7301898606995")
