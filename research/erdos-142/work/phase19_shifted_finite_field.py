"""Round the certified shifted and critical area intervals for odd prime grids."""
from fractions import Fraction as Q
from math import ceil, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


if __name__ == "__main__":
    # Bounds from ShiftedCutConstant.theta_bounds and CriticalCutConstant.theta_bounds.
    sl, su = Q("0.2943146140666598"), Q("0.2943146140666602")
    cl, cu = Q("0.29396661"), Q("0.29396662")
    assert (sl - cu) * 54**2 > 1
    scale = 10**14
    root = isqrt(sl.numerator * scale**2 // sl.denominator)
    assert Q(root, scale) ** 2 < sl < su < Q(root + 1, scale) ** 2
    print(f"{root}/{scale} < sqrt(theta) < {root+1}/{scale}")
    winners = []
    for p in range(3, 54):
        if prime(p):
            old, new = ceil(cl * p**2), ceil(sl * p**2)
            assert old == ceil(cu * p**2) and new == ceil(su * p**2)
            if old < new:
                winners.append(p)
            print(f"p={p}: critical={old}, shifted={new}")
    assert winners == [17, 43, 47, 53]
    print("Strict improvement over critical rounding: 17, 43, 47 and every prime >= 53.")
