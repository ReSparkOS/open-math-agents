"""Exact finite checks for the prime-cover occupancy and singleton bounds."""
from itertools import product


def set_bits(mask, p):
    return [i for i in range(p) if mask & (1 << i)]


def check_carries(p):
    full = (1 << p) - 1
    subsets = {mask: set_bits(mask, p) for mask in range(1, full + 1)}
    addition = {}
    for a, b in product(subsets, repeat=2):
        addition[a, b] = sum(1 << z for z in {(i + j) % p for i in subsets[a] for j in subsets[b]})
    minus_double = {mask: sum(1 << ((-2 * i) % p) for i in values) for mask, values in subsets.items()}
    forced = missed = 0
    witness = None
    for a, b, c in product(subsets, repeat=3):
        n = a.bit_count() + b.bit_count() + c.bit_count()
        all_carries = addition[addition[a, c], minus_double[b]] == full
        if n >= p + 2:
            assert all_carries
            forced += 1
        if not all_carries:
            missed += 1
            if n == p + 1 and witness is None:
                witness = (subsets[a], subsets[b], subsets[c])
            if p == 3:
                sizes = sorted([a.bit_count(), b.bit_count(), c.bit_count()])
                assert sizes[1] == 1 and sizes[2] <= 2
    assert witness is not None
    print(f"p={p}: {(2**p-1)**3} subset triples; {forced} at threshold or above; "
          f"{missed} triples miss a carry; sharp witness {witness}")


def check_order_nine_orbits():
    checked = 0
    for masks in product(range(1, 8), repeat=3):
        labels = [set_bits(mask, 3) for mask in masks]
        sums = {(i+j+k) % 3 for i, j, k in product(*labels)}
        lifts = [[j+3*t for t in tags] for j, tags in enumerate(labels)]
        live = [any((sum(row)-3*row[j]) % 9 == 0 for row in product(*lifts)) for j in range(3)]
        assert live == [(j-1) % 3 in sums for j in range(3)]
        for heights in product(range(3), repeat=3):
            negative = [3*h > sum(heights) for h in heights]
            if not any(b and r for b, r in zip(negative, live)):
                assert sum(negative) <= min(3-len(sums), max(0, 5-sum(map(len, labels))))
            checked += 1
    print(f"Order-nine cover: {checked} labelled height triples and every proper base-orbit orientation.")


def check_singletons(n):
    rows = [((y-t) % n, y, (y+t) % n) for y, t in product(range(n), repeat=2)]
    for mask in range(1 << n):
        counts = [sum((mask >> i) & 1 for i in row) for row in rows]
        assert sum(c >= 2 for c in counts) == 3*mask.bit_count()**2 - 2*counts.count(3)
    print(f"Odd base of size {n}: singleton identity on all {2**n} subsets.")


if __name__ == "__main__":
    for p in (3, 5, 7):
        check_carries(p)
    check_singletons(9)
    check_order_nine_orbits()

