"""Exact checks for the product, dependent, and diffuse-spectrum examples."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def ternary_mass(weight):
    group = list(weight)
    count = Q(0)
    for x, d in product(group, repeat=2):
        y = tuple((v + w) % 3 for v, w in zip(x, d))
        z = tuple((v + 2 * w) % 3 for v, w in zip(x, d))
        count += weight[x] * weight[y] * weight[z]
    return count / len(group)**2


def coordinate_checks():
    t = (Q(1, 4), Q(1, 3), Q(1, 5))
    chi = (2, -1, -1)
    group = list(product(range(3), repeat=len(t)))
    base = {x: prod(1 - a * chi[v] for a, v in zip(t, x)) for x in group}
    ap = ternary_mass(base)
    assert ap == prod(1 - 2 * a**3 for a in t)
    varied = {x: base[x] + Q(1, 120) * chi[x[0]] * chi[x[1]] for x in group}
    assert min(varied.values()) >= 0 and sum(varied.values()) == len(group)
    for i, a in enumerate(t):
        for v in range(3):
            assert sum(varied[x] for x in group if x[i] == v) / 9 == 1 - a * chi[v]
    cap = 1 + max(t)
    cubic = 2 * sum(a**3 for a in t)
    assert cubic >= 1 - ap
    # Conjugate characters coincide after taking aligned real parts.
    prob = [2 * a**2 / cap for a in t]
    weighted_gain = Q(0)
    peak = Q(0)
    for bits in product((0, 1), repeat=len(t)):
        mass = prod(p if yes else 1 - p for yes, p in zip(bits, prob))
        sel = [i for i, yes in enumerate(bits) if yes]
        gain = sum(varied[x] * prod(1 - Q(chi[x[i]], 8) for i in sel)
                   for x in group) / len(group)
        weighted_gain += mass * gain
        peak = max(peak, gain)
        arcs = Counter()
        for x in group:
            arcs[tuple(x[i] for i in sel)] += varied[x]
        assert max(arcs.values()) / 3**(len(t)-len(sel)) >= gain
    direct = sum(varied[x] * prod(1 - p * Q(chi[v], 8)
                                   for p, v in zip(prob, x)) for x in group) / len(group)
    assert weighted_gain == direct >= 1 + 3 * cubic / (16 * cap)
    print(f"F3^3 product progression mass={ap}, cubic marginal signal={cubic}")
    print(f"dependent weight: 8 selectors; exact expected gain={direct}, best={peak}")

    hidden = {x: Q(3, 2) if sum(x) % 3 else 0 for x in product(range(3), repeat=2)}
    for i in range(2):
        assert all(sum(w for x, w in hidden.items() if x[i] == v) == 3 for v in range(3))
    assert ternary_mass(hidden) == Q(3, 4)
    print("F3^2 dependent set: zero coordinate signal, normalized progression mass=3/4")


def graph_check(q):
    squares = {x*x % q for x in range(q)}
    nu = next(v for v in range(1, q) if v not in squares)
    graph = {(x, y, (x*x - nu*y*y) % q) for x, y in product(range(q), repeat=2)}
    correlations = Counter()
    ap = 0
    for x, y, z in graph:
        for a, b, c in graph:
            correlations[((a-x) % q, (b-y) % q, (c-z) % q)] += 1
            ap += ((2*a-x) % q, (2*b-y) % q, (2*c-z) % q) in graph
    assert ap == q*q
    for a, b, c in product(range(q), repeat=3):
        expected = q if a or b else (q*q if not c else 0)
        assert correlations[a, b, c] == expected
    # For nonzero last frequency the rows constant in c have transform zero.
    # At last frequency zero, summing each row in c gives q^2 for ALL (a,b).
    assert all(sum(correlations[a,b,c] for c in range(q)) == q*q
               for a, b in product(range(q), repeat=2))
    normalized = Q(ap * q**3, len(graph)**3)
    assert normalized == Q(1, q)
    print(f"q={q}, nonsquare={nu}: {len(graph)} points, {ap} progressions; "
          f"all {q**3} shift counts exact, nonzero Fourier magnitudes in {{0,1/{q}}}")


if __name__ == "__main__":
    coordinate_checks()
    for prime in (3, 5, 7, 11, 17):
        graph_check(prime)
