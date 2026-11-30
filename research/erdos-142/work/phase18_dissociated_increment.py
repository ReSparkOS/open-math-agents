"""Exact checks for the cap and distinct-tuple Fourier increment arguments."""
from fractions import Fraction as F
from itertools import product
from math import prod


def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def neg(x):
    return (-x % 3) + 3 * (-(x // 3) % 3)


def mul(x, y):
    a, b = x % 3, x // 3
    c, d = y % 3, y // 3
    return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)


def eisenstein_mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c - b * d


def verify_cap():
    q = 9
    square = {mul(x, x) for x in range(q)}
    nu = next(i for i in range(1, q) if i not in square)
    cap = {(x, y, add(mul(x, x), neg(mul(nu, mul(y, y)))))
           for x, y in product(range(q), repeat=2)}
    assert len(cap) == 81
    rows = sum(tuple(neg(add(a, c)) for a, c in zip(x, z)) in cap
               for x, z in product(cap, repeat=2))
    assert rows == 81
    secant = sum((t, 0, t) in cap for t in range(q))
    assert secant == 2

    total = [0, 0]
    magnitudes = {}
    for r, s, t in product(range(q), repeat=3):
        counts = [0, 0, 0]
        for x, y, z in cap:
            phase = add(add(mul(r, x), mul(s, y)), mul(t, z))
            counts[(-2 * (phase % 3)) % 3] += 1
        # Character root omega obeys 1+omega+omega^2=0.
        a, b = counts[0] - counts[2], counts[1] - counts[2]
        magnitude_squared = a*a - a*b + b*b
        magnitudes[magnitude_squared] = magnitudes.get(magnitude_squared, 0) + 1
        expected = 81**2 if r == s == t == 0 else (81 if t else 0)
        assert magnitude_squared == expected
        cube = eisenstein_mul(eisenstein_mul((a, b), (a, b)), (a, b))
        total[0] += cube[0]
        total[1] += cube[1]
    assert total[1] == 0
    assert F(total[0], len(cap)**3) == F(rows * q**3, len(cap)**3) == F(1, 9)
    print(f"F9 cap {len(cap)}, ordered progressions {rows}, secant {secant}")
    print(f"Raw squared Fourier magnitudes and counts {sorted(magnitudes.items())}")


def verify_tuples():
    dimension, draws = 4, 3
    sites = list(product(range(3), repeat=dimension))
    # The last condition excludes a joint event, yielding a non-product set.
    family = [x for x in sites if sum(x) % 5 < 3 and x[:2] != (2, 1)]
    weights = [F(i, 10) for i in (1, 2, 3, 4)]
    phases = (0, 1, 2, 1)
    tuples = list(product(range(dimension), repeat=draws))
    distinct = [t for t in tuples if len(set(t)) == draws]
    def re(j):
        return 1 if j % 3 == 0 else F(-1, 2)

    for t in distinct:
        mean = sum(prod(1 + re(x[i] + phases[i])/F(2) for i in t) for x in sites)
        assert mean == len(sites)
    gain = F(0)
    for x in family:
        factors = [1 + re(x[i] + phases[i])/F(2) for i in range(dimension)]
        mass = sum(w*h for w, h in zip(weights, factors))
        tilted = [w*h/mass for w, h in zip(weights, factors)]
        weighted = sum(prod(weights[i]*factors[i] for i in t) for t in distinct)
        no_repeat = sum(prod(tilted[i] for i in t) for t in distinct)
        assert weighted == mass**draws * no_repeat
        assert no_repeat >= 1 - 3*sum(w*w for w in tilted)
        assert all(v <= 3*w for v, w in zip(tilted, weights))
        gain += weighted
    assert F(982, 1000)*F(3, 2)*F(9, 10) > F(5, 4)
    print(f"Distinct tuple checks {len(distinct)}; tested sites {len(family)}")
    print(f"Exact average distinct-tuple weight {gain / len(family)}")


if __name__ == "__main__":
    verify_cap()
    verify_tuples()
