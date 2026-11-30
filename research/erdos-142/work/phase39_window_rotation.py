"""Exact small-instance referee for the direction choice and scrambled cap."""

from fractions import Fraction
from itertools import product


def distance(k, p):
    k %= p
    return min(k, p - k)


def majorant(s, p):
    return sum(
        Fraction(p, 4 * distance(k, p) * distance(k * s, p)) for k in range(1, p)
    )


def check_rotation(p):
    bounds = [majorant(s, p) for s in range(1, p)]
    harmonic = sum(Fraction(1, k) for k in range(1, (p + 1) // 2))
    assert sum(bounds) / (p - 1) == Fraction(p, p - 1) * harmonic**2
    # Rotate the interval to begin at zero. Start and prefix length remain free.
    checks = 0
    for s, bound in enumerate(bounds, 1):
        for q in range(1, p):
            for start in range(p):
                n = 0
                x = start
                max_error_num = 0
                for length in range(1, p + 1):
                    n += x < q
                    x = (x + s) % p
                    max_error_num = max(max_error_num, abs(p * n - length * q))
                assert max_error_num * bound.denominator <= p * bound.numerator
                checks += p
    return checks


def is_cap(points, modulus=None):
    a = set(points)
    for x in a:
        for y in a:
            if x == y:
                continue
            z = 2 * y - x
            if (z % modulus if modulus else z) in a:
                return False
    return True


def windows(n, minimum):
    for step in range(1, (n - 1) // (minimum - 1) + 1):
        for start in range(n):
            sites = list(range(start, n, step))
            for length in range(minimum, len(sites) + 1):
                yield (start, step, length), sites[:length]


def check_construction():
    n, p, m, q = 59, 127, 7, 8
    tags, letters = [0, 1, 3], [0, 1, 3]
    assert is_cap(tags, m) and is_cap(letters, q)
    minimum = 18
    tests = list(windows(n, minimum))
    max_step = (n - 1) // (minimum - 1)
    u = {s: majorant(s, p) for s in range(1, p)}
    a = min(range(1, p), key=lambda v: sum(u[d*v % p] for d in range(1, max_step+1)))
    inverse_m = pow(m, -1, p)
    for (start, step, length), sites in tests:
        for j in tags:
            by_source = sum(
                (m*a*x % p) < m*q and (m*a*x % p) % m == j for x in sites
            )
            by_arc = sum((a*x-inverse_m*j) % p < q for x in sites)
            assert by_source == by_arc
            assert abs(Fraction(by_source)-Fraction(length*q, p)) <= u[a*step % p]
    # Enumerate ALL independent shifts; the asymptotic size hypotheses are
    # not asserted here. Verify AP-freeness and exact first moments on each test.
    sums = [0] * len(tests)
    inputs = 0
    best = None
    for offsets in product(range(q), repeat=len(tags)):
        source = {
            j+m*((letter+shift) % q)
            for j, shift in zip(tags, offsets) for letter in letters
        }
        A = {x for x in range(n) if m*a*x % p in source}
        assert is_cap(source, p) and is_cap(A)
        mask = sum(1 << x for x in A)
        worst, worst_length = 0, 1
        for i, ((_, _, length), sites) in enumerate(tests):
            count = sum(x in A for x in sites)
            sums[i] += count
            dev = abs(n*count-len(A)*length)
            if dev*worst_length > worst*length:
                worst, worst_length = dev, length
        if A:
            rel = Fraction(worst, len(A)*worst_length)
            item = (rel, -len(A), mask)
            best = item if best is None else min(best, item)
        inputs += 1
    for i, (_, sites) in enumerate(tests):
        visits = sum((m*a*x % p)<m*q and (m*a*x % p)%m in tags for x in sites)
        assert Fraction(sums[i], inputs) == Fraction(len(letters)*visits, q)
    print(f"N={n} p={p} M={m} Q={q} selected slope={a}")
    print(f"independent translations={inputs} tested ordinary windows={len(tests)}")
    print(f"best tested max relative deviation={best[0]} card={-best[1]} mask={best[2]:#x}")


if __name__ == "__main__":
    for prime in [7, 13, 19, 31]:
        print(f"p={prime}: {check_rotation(prime)} exact cyclic interval discrepancy tests")
    check_construction()
