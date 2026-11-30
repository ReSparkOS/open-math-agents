"""Exact finite checks for the prime cyclic restricted-support example.

Run with Python 3. The finite Fourier checks use a genuine prime and two
digits. The last check evaluates the analytic variance majorant for d=m**3.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt


B = 128
D = 2
P = 2**61 - 1
FREQ = (-2, -1, 0, 1, 2)


def is_mersenne_prime(p):
    if p < 3 or any(p % k == 0 for k in range(2, isqrt(p) + 1)):
        return False
    residue = 4
    modulus = 2**p - 1
    for _ in range(p - 2):
        residue = (residue * residue - 2) % modulus
    return residue == 0


def digit_spectrum(t, digits):
    result = {}
    for labels in product(FREQ, repeat=digits):
        k = sum(w * B**j for j, w in enumerate(labels)) % P
        assert k not in result
        result[k] = t ** sum(w != 0 for w in labels)
    return result


def multiply(f, g):
    result = defaultdict(Q)
    for x, a in f.items():
        for y, b in g.items():
            result[(x + y) % P] += a * b
    return result


def inner(f, g):
    return sum(a * g.get((-x) % P, 0) for x, a in f.items())


def markov_path(v0, u, v):
    # Integrate coefficients at the three intermediate vertices of the
    # length-four path. Opposite orientations cancel there. Only the first
    # and last vertices are left, recording a prime-group difference.
    weights = (v0, u, v, v0)
    path = defaultdict(Q)
    for edges in product(FREQ, repeat=4):
        if any(edges[i] - edges[i + 1] != 0 for i in range(3)):
            continue
        mass = Q(1)
        for w, weight in zip(edges, weights):
            mass *= weight if w else 1
        path[(edges[0], -edges[-1])] += mass
    result = defaultdict(Q)
    for terms in product(path, repeat=D):
        x = sum(k * B**i for i, (k, _) in enumerate(terms)) % P
        y = sum(k * B**i for i, (_, k) in enumerate(terms)) % P
        assert (x + y) % P == 0
        mass = Q(1)
        for term in terms:
            mass *= path[term]
        result[x] += mass
    return result


def main():
    assert is_mersenne_prime(61) and P > B ** (3 * D)
    bounded = list(product(range(-12, 13), repeat=D))
    zeros = [k for k in bounded
             if sum(n * B**i for i, n in enumerate(k)) % P == 0]
    assert zeros == [(0,) * D]
    print(f"prime P={P}, b={B}, d={D}: {len(bounded)} bounded words, unique zero")

    s, h = Q(1, 20), Q(1, 2)
    weight = digit_spectrum(-s, D)
    corr = {x: a * a for x, a in weight.items()}
    assert corr == digit_spectrum(s * s, D)
    ap = sum(a * a * weight.get((-2 * x) % P, 0) for x, a in weight.items())
    assert ap == (1 - 2 * s**3) ** D
    squares = multiply(weight, weight)
    one_digit = digit_spectrum(-s, 1)
    one_squared = multiply(one_digit, one_digit)
    assert inner(squares, squares) == inner(one_squared, one_squared) ** D
    tilt = digit_spectrum(h * s, D)
    assert inner(tilt, tilt) == (1 + 4 * h**2 * s**2) ** D
    assert inner(tilt, corr) == (1 + 4 * h * s**3) ** D
    print(f"{len(corr)} correlation modes; AP={ap}; fourth moment and two tilt identities exact")

    v0, u, v = Q(1, 8), Q(1, 10), Q(1, 13)
    gain = v0**2 * u * v
    assert markov_path(v0, u, v) == digit_spectrum(gain, D)
    print(f"four-kernel factorization: {len(corr)} exact prime-group multipliers, lambda={gain}")

    # Exact Jensen/Chebyshev input in a nontrivial interval on the same group.
    r, length = 1, P // B
    assert 2 * length - 1 < P
    tail = {k * B % P: a for k, a in digit_spectrum(s**2, 1).items()}
    assert tail[0] == 1 and inner(tail, tail) == (1 + 4 * s**4) ** (D - r)
    print(f"r={r}, interval length={length}, difference interval size={2*length-1}")

    # By the binomial theorem, (1+x)^n <= (1-n*x)^(-1) when 0<=n*x<1.
    errors = []
    for m in (128, 1024, 4096):
        d, r = m**3, m**2 // 4
        nx = Q(4 * (d - r), m**4)
        bound = nx / (1 - nx)
        assert 0 < bound < Q(4, m - 4) and 4 * r == m**2
        errors.append(bound)
        print(f"m={m}: variance majorant {bound} < 4/(m-4)")
    assert errors[2] < errors[1] < errors[0]


if __name__ == "__main__":
    main()
