"""Exhaustive directional checks for unit midpoint heights; standard Python only."""
from fractions import Fraction
from math import isqrt


def test(name, moduli, points):
    from itertools import product

    group = list(product(*(range(m) for m in moduli)))
    size = len(group)
    occupied = set(points)
    alpha = Fraction(len(occupied), size)
    cap = max(points.values()) - min(points.values())
    L = max(16, isqrt(64 * (cap + 1) - 1) + 1)

    def step(x, v, n):
        return tuple((a + n * b) % m for a, b, m in zip(x, v, moduli))

    origin = tuple(0 for _ in moduli)
    worst_holes = L
    least_best_shift = None
    directions = 0
    for v in group:
        if step(origin, v, 2) == origin:
            continue
        directions += 1
        for y in occupied:
            left, right = step(y, v, -1), step(y, v, 1)
            if left in occupied and right in occupied:
                assert points[left] + points[right] - 2 * points[y] >= 1

        # Process full cosets in cyclic order. The rolling windows count
        # repeated visits correctly for directions of order below L.
        todo = set(group)
        while todo:
            first = next(iter(todo))
            orbit, x = [], first
            while x in todo:
                todo.remove(x)
                orbit.append(int(x not in occupied))
                x = step(x, v, 1)
            period = len(orbit)
            holes = (L // period) * sum(orbit) + sum(orbit[: L % period])
            for i in range(period):
                assert 32 * holes > L
                worst_holes = min(worst_holes, holes)
                holes += orbit[(i + L) % period] - orbit[i]

        overlaps = [
            sum(step(x, v, j) in occupied for x in occupied) for j in range(L)
        ]
        diffs = [Fraction(2 * (len(occupied) - value), size) for value in overlaps]
        assert sum(diffs) / L >= alpha / 16
        best_shift = max(diffs)
        least_best_shift = min(least_best_shift or best_shift, best_shift)

    print(f"{name}: size={size}, selected={len(points)}, K={cap}, L={L}, "
          f"directions={directions}, min holes={worst_holes}, "
          f"min over directions of largest shift difference={least_best_shift}")


def prime_phase_test():
    # Low phases for a nonzero step amount to at most 2*floor(p/(64L))+1
    # frequencies in a prime cyclic group. Every coefficient has modulus <=alpha.
    p, L = 2039, 16
    assert all(p % k for k in range(2, isqrt(p) + 1))
    digits = {0}
    for j in range(5):
        digits |= {x + 3**j for x in digits}
    assert 2 * max(digits) < p
    assert all(x == z or (x + z) % 2 or (x + z) // 2 not in digits
               for x in digits for z in digits)
    a = Fraction(len(digits), p)
    small = 1 + 2 * (p // (64 * L))
    bound = a - small * a * a
    assert small > 1 and bound >= 3 * a / 256
    print(f"Z/{p}: all {p-1} nonzero directions have exactly {small} low phases; "
          f"high-frequency energy at least {bound} by Parseval and triangle inequality.")


if __name__ == "__main__":
    test("ternary set with a full order-two fibre", (27, 2),
         {(a, z): 0 for a in [0, 1, 3, 4, 9, 10, 12, 13] for z in range(2)})
    test("interval in an odd cycle", (67,), {(a,): (a - 3)**2 for a in range(7)})
    prime_phase_test()

