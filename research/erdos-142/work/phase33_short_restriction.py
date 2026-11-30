"""Exact host-density and affine-restriction checks. Run with standard Python 3."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import isqrt


@lru_cache(maxsize=None)
def rows(n, q):
    return tuple(tuple(x + j * d for j in range(q))
                 for d in range(1, (n - 1) // (q - 1) + 1)
                 for x in range(n - (q - 1) * d))


def row_mask(row):
    return sum(1 << i for i in row)


def exact_caps(nmax, q):
    sizes = [0]
    witnesses = [0]
    for n in range(1, nmax + 1):
        edges = [row_mask(row) for row in rows(n, q)]
        best = max((mask for mask in range(1 << n)
                    if all(mask & edge != edge for edge in edges)), key=int.bit_count)
        sizes.append(best.bit_count())
        witnesses.append(best)
    return sizes, witnesses


def check_blocks(n, q, s, t, sizes, witnesses):
    g = 1 + s + t
    m = max(1, n // g)
    length = min(n, int(g))
    raw = {2 * length * j + i for j in range(m) if witnesses[m] >> j & 1
           for i in range(length)}
    assert 4 * length * m >= n and length * m <= n
    assert len(raw) == length * sizes[m] and max(raw) < 2 * length * m
    left = {x for x in raw if x < n}
    right = {x - n for x in raw if x >= n}
    host = max((left, right), key=len)
    assert host <= set(range(n))
    assert 4 * m * len(host) >= n * sizes[m]
    starts = [0] * n
    for row in rows(n, q):
        if row[1] - row[0] > s and all(x in host for x in row):
            starts[row[0]] += 1
    assert max(starts) <= t
    return m, len(host)


def indicator_profiles(nmax, q):
    sizes, witnesses = exact_caps(nmax, q)
    nprofiles = nhosts = 0
    for n in range(1, nmax + 1):
        max_gap = (n - 1) // (q - 1)
        exceptions = sorted({0, 1, 2, max_gap, n + 2})
        budgets = [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1),
                   Fraction(3, 2), Fraction(7, 3), n + Fraction(3, 5)]
        opt = {(s, t): 0 for s in exceptions for t in budgets}
        edges = [(row[1] - row[0] - 1, row_mask(row)) for row in rows(n, q)]
        for mask in range(1 << n):
            size = mask.bit_count()
            charges = [0] * max_gap
            for d, edge in edges:
                charges[d] += (mask & edge) == edge
            ordered = sorted(charges, reverse=True)
            for s in exceptions:
                residual = sum(ordered[s:])
                for t in budgets:
                    if residual * t.denominator <= size * t.numerator:
                        opt[s, t] = max(opt[s, t], size)
            nhosts += 1
        for (s, t), best in opt.items():
            m, block_size = check_blocks(n, q, s, t, sizes, witnesses)
            assert block_size <= best and 3 * m * best <= 16 * n * sizes[m]
        nprofiles += len(opt)
    return nhosts, nprofiles


@lru_cache(maxsize=None)
def prime_above(n):
    return next(p for p in range(n + 1, 2 * n)
                if all(p % d for d in range(2, isqrt(p) + 1)))


def orbit_case(weights, excluded, m, q):
    n = len(weights)
    p = prime_above(2 * n)
    total = sum(weights)
    images = list(weights) + [0] * (p - n)
    raw_charge = residual = 0
    for row in rows(n, q):
        cost = min(weights[j] for j in row)
        raw_charge += cost
        if row[1] - row[0] not in excluded:
            residual += cost
    assert raw_charge <= residual + len(excluded) * total
    qrows = rows(m, q)
    assert len(qrows) <= (m - 1) ** 2 // 4
    good_count = mass = charge = good_mass = good_charge = 0
    for b in range(1, p):
        good = all(b * j % p not in excluded and -b * j % p not in excluded
                   for j in range(1, (m - 1) // (q - 1) + 1))
        good_count += good
        for a in range(p):
            sampled = [images[(a + b * j) % p] for j in range(m)]
            occupied = [row for row in qrows if all(sampled[j] for j in row)]
            deleted = {min(row, key=sampled.__getitem__) for row in occupied}
            cost = sum(min(sampled[j] for j in row) for row in occupied)
            assert sum(sampled[j] for j in deleted) <= cost
            assert all(any(j in deleted for j in row) for row in occupied)
            mass += sum(sampled)
            charge += cost
            if good:
                good_mass += sum(sampled)
                good_charge += cost
    assert mass == (p - 1) * m * total
    assert charge == 2 * len(qrows) * raw_charge
    assert good_count >= p - 1 - len(excluded) * m
    assert good_mass == good_count * m * total and good_charge <= 2 * len(qrows) * residual
    if total and m * (total + len(excluded) * total + residual) <= n * total:
        assert 4 * charge <= mass
    return p * (p - 1)


def weighted_examples(q):
    cases = samples = 0
    for n in range(1, 5):
        gaps = range(1, (n - 1) // (q - 1) + 1)
        for w in product(range(3), repeat=n):  # weights in units of one half
            for s in range(len(gaps) + 1):
                for excluded in combinations(gaps, s):
                    for m in range(1, n + 1):
                        samples += orbit_case(w, set(excluded), m, q)
                        cases += 1
    for n in (7, 8, 9):
        sites = range(n)
        for w in ([2] * n, [2 * (i % 3 != 1) for i in sites], [(i * i + 1) % 3 for i in sites]):
            for excluded in (set(), {1}, {2}, {1, 3}):
                for m in (2, 3, n):
                    samples += orbit_case(w, excluded, m, q)
                    cases += 1
    return cases, samples


if __name__ == "__main__":
    totals = [0, 0, 0, 0]
    print("q | hosts at N=1..12 | exact budget profiles | weighted cases | sampled affine maps")
    for length in (3, 4, 5, 7, 13):
        counts = (*indicator_profiles(12, length), *weighted_examples(length))
        totals = [total + count for total, count in zip(totals, counts)]
        print(length, *counts, sep=" | ")
    print("Total", *totals, sep=" | ")
    print("PASS: uniform comparability, matching block budgets and both affine row-charge estimates.")
