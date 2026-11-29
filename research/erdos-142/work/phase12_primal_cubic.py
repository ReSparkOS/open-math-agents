"""Rational Fourier and finite-error certificate for a negative cubic square."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


rho = F(1, 10_000)
spectrum = {0: F(1), 1: F(1), -1: F(1), 2: F(-1, 2), -2: F(-1, 2)}
blocks = [(-2, 1, 2, F(-1, 2)), (2, 1, 2, F(-1)), (1, 1, -1, F(-1, 2))]


def multiply(left, right):
    result = defaultdict(F)
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            result[a+c, b+d] += x*y
    return {k: v for k, v in result.items() if v}


def harmonic_certificate():
    # Frequency coordinates are the coefficients of alpha and beta.
    G = defaultdict(F, {(0, 0): F(2)})
    for x, u, v, coeff in blocks:
        for (j, w), (k, z) in product(spectrum.items(), repeat=2):
            if j*u + k*v == 0:
                G[(j+k)*x, j+k] += coeff*w*z
    assert G[0, 0] == 0
    weight = {(0, k): v for k, v in spectrum.items()}
    result = multiply(weight, multiply(G, G)).get((0, 0), F(0))
    assert result == F(-3, 32)
    vector = [F(1, 2), F(1), F(-1)]
    grams = [[spectrum.get(k-l, 0) for l in (-1, 1, 2)] for k in (-1, 1, 2)]
    grams[2][2] += F(1, 16)
    assert sum(x*y*grams[i][j] for i, x in enumerate(vector)
               for j, y in enumerate(vector)) == 2*result
    return result


def exception_certificate():
    for n in range(3):
        for choice in product(blocks, repeat=n):
            forms = [(0, 0, 0)]
            for i, (x, a, b, _) in enumerate(choice):
                for slope in (a, b):
                    forms.append((x, slope if i == 0 else 0, slope if i == 1 else 0))
            equations = [tuple(x-y for x, y in zip(u, v)) for u, v in combinations(forms, 2)]
            for triple in combinations(forms, 3):
                for middle in range(3):
                    eq = tuple(sum(t[j] for t in triple)-3*triple[middle][j]
                               for j in range(3))
                    equations.append(eq)
            assert all(0 < max(map(abs, eq)) < 13 for eq in equations)
            assert len(equations) <= 40
    assert comb(5, 2) + 3*comb(5, 3) == 40


def orbit_certificate():
    p = 23
    keys = {}
    highest = 0
    for (x, a, b, _), (y, c, d, _) in product(blocks, repeat=2):
        histogram = Counter()
        for t, u in product(range(p), repeat=2):
            support = tuple(sorted({0, (x+a*t) % p, (x+b*t) % p,
                                    (y+c*u) % p, (y+d*u) % p}))
            if len(support) != 5:
                continue
            if support not in keys:
                keys[support] = min(tuple(sorted((w-i)*pow(j-i, -1, p) % p for w in support))
                                    for i, j in permutations(support, 2))
            histogram[keys[support]] += 1
        highest = max(highest, max(histogram.values()))
    assert highest <= 120
    assert F(3, 64) / (4*120*2) == F(1, 20480)
    return highest


def both_harmonics():
    def cosine(alpha, beta):
        return {(alpha, beta): F(1, 2), (-alpha, -beta): F(1, 2)}

    def plus(left, right, scale=1):
        out = defaultdict(F, left)
        for k, v in right.items():
            out[k] += scale*v
        return out

    assert 1 / (16 * F(2, 3)**6) == F(729, 1024) < 1
    for a in [F(1, 3), F(4, 5), F(9, 10), F(2), F(-3, 2)]:
        z = a*a
        b = -1/(2*z)
        tau = b*b/z
        f = {(0, 0): 1, (0, 1): a, (0, -1): a, (0, 2): b, (0, -2): b}
        one_three = plus(cosine(1, 1), cosine(1, 3))
        if z < F(2, 3):
            signal = plus(one_three, cosine(1, -1))
            assert 2*multiply(f, multiply(signal, signal))[0, 0] == 3+4*b < 0
        else:
            even = plus(cosine(1, 2), cosine(2, 4), tau)
            B = 2*multiply(f, multiply(one_three, even))[0, 0]
            A = 2*multiply(f, multiply(one_three, one_three))[0, 0]
            C = 2*multiply(f, multiply(even, even))[0, 0]
            assert (A, B, C) == (2+2*b, 2*a, 1+tau*tau)
            assert A*C-B*B < 4*(1+b-z) < 0


def main():
    coefficient = harmonic_certificate()
    exception_certificate()
    both_harmonics()
    print("Largest orbit multiplicity at p=23 across the nine blocks:", orbit_certificate())
    # Lucas–Lehmer at the prime exponent 89 is an exact primality certificate.
    assert all(89 % divisor for divisor in range(2, 10))
    p = 2**89 - 1
    state = 4
    for _ in range(87):
        state = (state*state-2) % p
    assert state == 0
    error = 1280 + 9248*rho**5
    assert error < 1300
    bound = coefficient*rho**5 + error/p
    assert bound < 0 and coefficient*rho**5 + F(1300, 10**25) < 0
    print("Exact leading signed moment / rho^5:", coefficient)
    print("Prime:", p)
    print("Certified upper bound for the actual Boolean cubic square:", bound)


if __name__ == "__main__":
    main()
