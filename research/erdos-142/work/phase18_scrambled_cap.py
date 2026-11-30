"""Exact finite checks of residue-fibre cap construction in a prime cyclic group.

Only the sizes of the toy inputs are small. The code tests the modular
construction and shift averages, not the asymptotic concentration bound.
"""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random


def is_cap(sites, modulus):
    return all((2 * y - x) % modulus not in sites
               for x in sites for y in sites if x != y)


def half_interval_cap(modulus):
    sites = set()
    for x in range((modulus + 1) // 2):
        with_x = sites | {x}
        if is_cap(with_x, modulus):
            sites = with_x
    return sites


def forbidden(tags, modulus, prime):
    residues = {0, prime % modulus, (-prime) % modulus}
    return [(a, b, c) for a, b, c in product(sorted(tags), repeat=3)
            if a <= c and (a != b or b != c) and (a + c - 2*b) % modulus in residues]


def fibres(tags, shifts, cap, modulus, q):
    return {j + modulus * ((v + shifts[j]) % q) for j in tags for v in cap}


def physical_rows(points, prime):
    rows = []
    for a, b in product(sorted(points), repeat=2):
        c = (2*b-a) % prime
        if a != b and a <= c and c in points:
            assert (a+c-2*b) % prime == 0
            rows.append((a, b, c, (a+c-2*b) // prime))
    return rows


def projected_shift_checks(prime, modulus, q, cap):
    # Fixed translated Bohr tests, a selective pair of residues, and the
    # uncovered tail. All q rotations of EVERY fibre are averaged exactly.
    def centered(v):
        return min(v % prime, (-v) % prime)
    tests = [
        {x for x in range(prime) if centered(3*(x-4)) <= prime//6},
        {x for x in range(prime) if centered(3*(x-4)) <= prime//5
         and centered(11*(x-4)) <= prime//6},
        {x for x in range(prime) if x % modulus in (1, 3)},
        set(range(modulus*q, prime)),
    ]
    for j in range(modulus):
        for test in tests:
            hits = sum(j + modulus*((v+t) % q) in test for v in cap for t in range(q))
            expected = len(cap) * len(test.intersection(range(j, modulus*q, modulus)))
            assert hits == expected
    return len(tests)


def run(prime, modulus, seed):
    assert all(prime % k for k in range(2, isqrt(prime)+1))
    assert modulus % 2 and prime % modulus
    q = prime // modulus
    cap = half_interval_cap(q)
    assert len(cap) >= 3 and is_cap(cap, q)
    rng = Random(seed)
    # Toy activation intentionally denser so physical +/-prime rows are common.
    active = {j for j in range(modulus) if rng.randrange(100) < 43}
    shifts = [rng.randrange(q) for _ in range(modulus)]
    raw = fibres(active, shifts, cap, modulus, q)
    before = physical_rows(raw, prime)
    rows = forbidden(active, modulus, prime)
    row_set = set(rows)
    for a,b,c,_ in before:
        u,v,w = a%modulus, b%modulus, c%modulus
        assert (min(u,w),v,max(u,w)) in row_set

    # Check ordered two-tag rows independently over the entire tag universe.
    # a=c gives two solutions b per a since 2 is invertible; a=b and b=c
    # each likewise give two. All three equality types are disjoint.
    ordered = [(a,b,c) for a,b,c in product(range(modulus), repeat=3)
               if len({a,b,c}) == 2 and (a+c-2*b) % modulus in
               {0, prime % modulus, (-prime) % modulus}]
    assert len(ordered) == 6 * modulus
    kinds = Counter((k, len({a%modulus,b%modulus,c%modulus})) for a,b,c,k in before)
    remaining = set(active)
    for a,b,c in rows:
        if {a,b,c} <= remaining:
            remaining.remove(b)
    assert len(active - remaining) <= len(rows) and not forbidden(remaining, modulus, prime)
    after = fibres(remaining, shifts, cap, modulus, q)
    assert len(raw) == len(active) * len(cap) and len(after) == len(remaining) * len(cap)
    assert is_cap(after, prime) and not physical_rows(after, prime)
    split = sum(min(cap)+shifts[j] < q <= max(cap)+shifts[j] for j in remaining)
    tests = projected_shift_checks(prime, modulus, q, cap)
    print(f"P={prime} M={modulus} Q={q} |T|={len(cap)} active={len(active)} "
          f"retained={len(remaining)} |A|={len(after)} split={split} "
          f"pre-rows={sorted(kinds.items())}; post-rows=0; {tests} projection tests")
    return kinds, split


def without_pruning(n, m, seed):
    # m=27 makes the prescribed Bernoulli parameter exactly 1/36.
    assert m == 27
    q = n // m
    cap = half_interval_cap(q)
    rng = Random(seed)
    for trial in range(1, 10001):
        tags = {j for j in range(m) if rng.randrange(36) == 0}
        shifts = [rng.randrange(q) for _ in range(m)]
        split = any(min(cap)+shifts[j] < q <= max(cap)+shifts[j] for j in tags)
        if len(tags) >= 2 and split and not forbidden(tags, m, n):
            break
    else:
        raise AssertionError("no accepted Bernoulli toy draw")
    points = fibres(tags, shifts, cap, m, q)
    assert len(points) == len(tags)*len(cap) and is_cap(points, n)
    assert not physical_rows(points, n)
    assert projected_shift_checks(n, m, q, cap) == 4

    # An ordinary cap crossing the Q seam exposes the distinction. Its
    # true cyclic failure becomes an ambient row iff m divides n.
    ordinary_only = {0, 1, q-1}
    assert not is_cap(ordinary_only, q)
    bad_points = {m*x for x in ordinary_only}
    bad_rows = physical_rows(bad_points, n)
    assert bool(bad_rows) == (n % m == 0)
    if n % m == 0:
        assert any(carry == 1 for *_, carry in bad_rows)
        if q % 2 == 0:
            order_two = {0, m*(q//2)}
            assert any(a == c != b for a,b,c,_ in physical_rows(order_two,n))
    print(f"no pruning: N={n}, M={m}, Q={q}, N%M={n%m}, tags={sorted(tags)}, "
          f"|A|={len(points)}, accepted draw {trial}, actual rows=0, "
          f"ordinary-only control rows={len(bad_rows)}")


if __name__ == "__main__":
    totals = Counter()
    split_fibres = 0
    for params in ((257, 15, 112), (509, 25, 23), (1009, 35, 14), (1201, 41, 53)):
        counts, split = run(*params)
        totals.update(counts)
        split_fibres += split
    assert split_fibres >= 2
    assert all(totals[(k, 2)] and totals[(k, 3)] for k in (-1, 1))
    print("Validated both physical wrap signs for two-tag and three-tag rows, "
          "and checked split rotations in surviving fibres.")
    # Dividing and nondividing tags for both parities, plus a prime ambient.
    for ambient in (270, 297, 280, 295, 293):
        without_pruning(ambient, 27, 425+ambient)
