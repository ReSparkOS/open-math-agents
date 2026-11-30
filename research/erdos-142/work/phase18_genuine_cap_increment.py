"""Run with Python 3.10+ and the standard library. All assertions use exact arithmetic."""

from fractions import Fraction
from itertools import product
from math import isqrt


def digits(value, p, n):
    return tuple(value // p**i % p for i in range(n))


def encode(coefficients, p):
    return sum(a * p**i for i, a in enumerate(coefficients))


def finite_case(p, polynomial, all_hyperplanes=False):
    # polynomial includes its monic leading coefficient. Elements use low digit first.
    h = len(polynomial) - 1
    Q = p**h
    q = Q**2
    coeff = [digits(x, p, h) for x in range(Q)]

    def mult(a, b):
        v = [0] * (2*h-1)
        for i, x in enumerate(coeff[a]):
            for j, y in enumerate(coeff[b]):
                v[i+j] += x*y
        for top in range(2*h-2, h-1, -1):
            for j in range(h):
                v[top-h+j] -= polynomial[j] * v[top]
        return encode([x % p for x in v[:h]], p)

    mul = [[mult(a, b) for b in range(Q)] for a in range(Q)]
    assert all(len(set(row)) == Q for row in mul[1:])
    add = [[encode([(i+j) % p for i, j in zip(a, b)], p) for b in coeff] for a in coeff]
    neg = [encode([(-i) % p for i in a], p) for a in coeff]
    delta = next(i for i in range(1, Q) if i not in {mul[x][x] for x in range(Q)})

    def field_sum(a, b):
        return add[a % Q][b % Q] + Q*add[a // Q][b // Q]

    def square(z):
        a, b = z % Q, z // Q
        ab = mul[a][b]
        return add[mul[a][a]][mul[delta][mul[b][b]]] + Q*add[ab][ab]

    sq = [square(x) for x in range(q)]
    assert len(set(sq)) == (q+1)//2
    w = next(Q+i for i in range(Q) if Q+i not in set(sq))
    A = {(x, y) for x in range(q) for y in (sq[x], field_sum(sq[x], w))}
    assert len(A) == 2*q

    # Directly count every ordered choice of left endpoint and midpoint.
    opposites = [neg[x % Q]+Q*neg[x//Q] for x in range(q)]
    doubles = [field_sum(x, x) for x in range(q)]
    reflect = [[field_sum(d, z) for z in opposites] for d in doubles]
    triples = sum((reflect[y][x], reflect[t][s]) in A for y, t in A for x, s in A)
    assert triples == len(A)
    assert Fraction(triples*q*q, len(A)**3) == Fraction(1, 4)

    # K is the low coefficient. The high coefficients of Y span the first h-r
    # digit directions, contain Im(w)=1, and have exactly Q/p^r elements.
    for r in range(h):
        hits = sum(y // Q < p**(h-r) for _, y in A)
        assert Fraction(hits*p**r, len(A)) == 1+Fraction(p**r-1, Q)
    hits = sum(y < Q for _, y in A)
    assert Fraction(hits*Q, len(A)) == Fraction(3, 2)-Fraction(1, Q)

    # Independent of the character-sum argument, enumerate all affine hyperplanes.
    if all_hyperplanes:
        pts = [digits(x, p, 2*h)+digits(y, p, 2*h) for x, y in A]
        best = 0
        for normal in product(range(p), repeat=4*h):
            if next((z for z in normal if z), 0) != 1:
                continue
            counts = [0]*p
            for point in pts:
                counts[sum(a*b for a, b in zip(point, normal)) % p] += 1
            best = max(best, max(counts))
        assert Fraction(best*p, len(A)) == 1+Fraction(p-1, Q)
    print(f"F_{q}^2: {len(A)} sites, {triples} ordered APs, "
          f"sharp flats verified through codimension {h-1}; codim-{h} example checked")


def cyclic_case(p):
    assert p % 120 == 1 and all(p % j for j in range(2, isqrt(p)+1))
    h = (p-1)//2
    M = h*p
    residues = {i*i % p for i in range(1, p)}
    assert all(j % p in residues for j in range(-6, 7) if j)
    g = next(j for j in range(2, p) if len({pow(j, i, p) for i in range(p-1)}) == p-1)
    w = next(j for j in range(1, p) if j not in residues)
    pairs = {(j, (pow(g, 2*j, p)+w*e) % p) for j in range(h) for e in (0, 1, 3)}
    A = {j + h*((z-j)*pow(h, -1, p) % p) for j, z in pairs}
    assert len(A) == 3*h
    cyclic = sum((2*y-x) % M in A for x in A for y in A)
    ordinary = sum(2*y-x in A for x in A for y in A)
    assert ordinary == cyclic == len(A)
    mass = Fraction(cyclic*M, len(A)**3)
    assert mass == Fraction(2*p, 9*(p-1))
    print(f"Z/{M}: {len(A)} sites, {cyclic} cyclic and {ordinary} ordinary ordered APs, ratio {mass}")


if __name__ == "__main__":
    finite_case(3, [1, 0, 1], all_hyperplanes=True)
    finite_case(3, [-1, -1, 0, 1])
    finite_case(5, [-2, 0, 1])
    for prime in (241, 601):
        cyclic_case(prime)
