"""Finite referee for a common signed frequency on a low-digit progression.

Ordinary counts and orthogonality are exact. Fourier coefficients use positive
exponentials and conditional normalization by the size of the individual
fiber. A frequency is counted as a witness only with a numerical safety margin.
"""

from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import pi


TOL = 1e-9


def cyclic_cap(sites, modulus):
    occupied = set(sites)
    half = pow(2, -1, modulus)
    return all(((x + z) * half) % modulus not in occupied
               for x, z in combinations(occupied, 2))


def greedy_cap(p):
    # Add in natural order as long as no new point in any of the three
    # progression roles completes a proper modular progression.
    modulus = p * p
    chosen = []
    for x in range(modulus):
        if all((x + y - 2 * z) % modulus and (x + z - 2 * y) % modulus
               and (y + z - 2 * x) % modulus
               for y, z in combinations(chosen, 2)):
            chosen.append(x)
    assert cyclic_cap(chosen, modulus)
    return chosen


def half_window(fiber, frequency, p):
    width = (p - 1) // 2
    counts = [sum((frequency * x - start) % p < width for x in fiber)
              for start in range(p)]
    assert sum(counts) == len(fiber) * width
    best = max(counts)
    return counts.index(best), Fraction(best, len(fiber)) - Fraction(width, p)


def inspect(p, sites, cutoff):
    assert len(set(sites)) == len(sites) and cyclic_cap(sites, p * p)
    # Directly count every ordered triple in the large group.
    total_zero = sum((x + z - 2 * y) % (p * p) == 0
                     for x, y, z in product(sites, repeat=3))
    assert total_zero == len(sites)
    fibers = {a: tuple(x // p for x in sites if x % p == a) for a in range(p)}
    D = [a for a in range(p) if len(fibers[a]) >= cutoff]
    beta = Fraction(cutoff, p)
    root = [exp(2j * pi * t / p) for t in range(p)]
    coeff = {a: [sum(root[t * u % p] for u in fibers[a]) / len(fibers[a])
                 for t in range(p)] for a in D}
    for a, coefficients in coeff.items():
        assert abs(sum(abs(x) ** 2 for x in coefficients)
                   - p / len(fibers[a])) < TOL
        assert abs(coefficients[0] - 1) < TOL

    low_rows = [(a, b, (2 * b - a) % p) for b in D for a in D
                if a != b and (2 * b - a) % p in D]
    assert low_rows, "the example must contain a proper low progression"
    witnesses = {t: set() for t in range(1, p)}
    wrong_sign_count = 0
    min_mass_gain = Fraction(1)
    best_windows = {}
    min_witnesses = p
    for a, b, c in low_rows:
        carry, remainder = divmod(a + c - 2 * b, p)
        assert remainder == 0 and carry in (-1, 0, 1)
        residue_count = Counter((u + w - 2 * v + carry) % p
                                for u, v, w in product(fibers[a], fibers[b], fibers[c]))
        denom = len(fibers[a]) * len(fibers[b]) * len(fibers[c])
        assert residue_count.total() == denom and residue_count[0] == 0
        # Sum_t e_p(tr) = p if r=0 and 0 otherwise, with the t=0
        # term removed. Here the coefficients before averaging are integers.
        nonzero_character_sum = sum(count * (p - 1 if r == 0 else -1)
                                    for r, count in residue_count.items())
        assert nonzero_character_sum == -denom
        # Reversing only the carry is a different integer equation.
        wrong_sign_count += residue_count[(2 * carry) % p]
        row_witnesses = []
        for t in range(p):
            parts = (coeff[a][t], coeff[c][t], coeff[b][2 * t % p])
            signed = root[carry * t % p] * parts[0] * parts[1] * parts[2].conjugate()
            direct = sum(count * root[r * t % p] for r, count in residue_count.items()) / denom
            assert abs(signed - direct) < TOL
            if t == 0 or min(map(abs, parts)) <= float(beta / 5) + TOL:
                continue
            if signed.real >= -float(beta ** 3 / 72) - TOL:
                continue
            row_witnesses.append(t)
            witnesses[t].add((a, b, c))
            for digit, frequency in ((a, t), (c, t), (b, 2 * t % p)):
                key = (digit, frequency)
                if key not in best_windows:
                    start, gain = half_window(fibers[digit], frequency, p)
                    best_windows[key] = (start, gain)
                    # Exact rational gain on the conditional fiber mass.
                    assert gain >= beta / 40
                    assert float(gain) + TOL >= abs(coeff[digit][frequency]) / (2 * pi)
                    min_mass_gain = min(min_mass_gain, gain)
        assert row_witnesses
        min_witnesses = min(min_witnesses, len(row_witnesses))

    M = len(low_rows)
    assert set.union(*witnesses.values()) == set(low_rows)
    global_bound = (19 * beta * M / (360 * len(D))) ** 2
    best_t = max(witnesses, key=lambda t: len(witnesses[t]))
    confirmed = len(witnesses[best_t])
    assert confirmed >= global_bound
    print(f"p={p}, cap size={len(sites)}, minimum fiber size={cutoff}, D={len(D)}, "
          f"ordered proper low APs={M}, wrong-carry solutions={wrong_sign_count}")
    print(f"  minimum signed witnesses per AP={min_witnesses}; t={best_t} witnesses "
          f"{confirmed}/{M}; guaranteed lower bound={global_bound}")
    print(f"  certified role-frequency windows={len(best_windows)}, "
          f"smallest exact conditional half-window mass gain={min_mass_gain}")
    return wrong_sign_count


if __name__ == "__main__":
    inspect(5, [0, 1, 3], 1)
    example = greedy_cap(17)
    print("Greedy cap mod 289:", example)
    assert inspect(17, example, 1) > 0
    assert inspect(17, example, 2) > 0
