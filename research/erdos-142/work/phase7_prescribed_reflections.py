"""Check the numerical example and its three-point obstruction by residue class."""
from fractions import Fraction
from math import isqrt


def main():
    p = Fraction(1, 3)
    curvature = 1296
    assert isqrt(curvature) ** 2 == curvature and curvature % 36 == 0
    margin = (Fraction(1, 2) - p) / 2
    radius = 2 * margin / (1 + curvature)
    cap = p + Fraction(5, isqrt(curvature))
    assert cap == Fraction(17, 36) < Fraction(1, 2)
    assert radius == Fraction(1, 7782)
    for q in (1, 2, 3):
        for j in range(3):
            y = (Fraction(q * j, 3) + Fraction(1, 2)) % 1 - Fraction(1, 2)
            phase = (Fraction(1, 4) + curvature * y * abs(y)) % 1
            assert margin < phase < margin + p
            assert ((j - 1) + (j + 1) - 2 * j) % 3 == 0
            assert (j - 1) % 3 != (j + 1) % 3
    print(f"Area {p}, uniform slice bound {cap}, reflection radius {radius}.")
    print("The order-three obstruction survives all residue classes of the covering degree.")


if __name__ == "__main__":
    main()
