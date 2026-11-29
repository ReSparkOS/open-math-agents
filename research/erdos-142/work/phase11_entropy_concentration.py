"""Exact finite checks for the uniform-in-alphabet sphere marginal estimate."""

from collections import Counter
from itertools import product
from math import gcd


def square_law(m, digits):
    counts = [1]
    for _ in range(digits):
        updated = [0] * (len(counts) + (m - 1) ** 2)
        for x in range(m):
            for radius, count in enumerate(counts):
                updated[radius + x * x] += count
        counts = updated
    return counts


def collisions_by_vector(m):
    total = m**3
    for u in product(range(1 - m, m), repeat=3):
        g = gcd(*u)
        if not g:
            continue
        v = tuple(i // g for i in u)
        l = max(map(abs, v))
        assert gcd(*v) == 1
        largest = next(i for i in range(3) if abs(v[i]) == l)
        i, j = (s for s in range(3) if s != largest)
        parity_rhs = -g * sum(s * s for s in v)
        if parity_rhs % 2:
            continue
        rhs = parity_rhs // 2
        residue_count = sum((a*v[i] + b*v[j] - rhs) % l == 0
                            for a, b in product(range(l), repeat=2))
        assert residue_count == l
        count = 0
        for a, b in product(range(m), repeat=2):
            if not (0 <= a + u[i] < m and 0 <= b + u[j] < m):
                continue
            rem = rhs - a*v[i] - b*v[j]
            c, r = divmod(rem, v[largest])
            if not r and 0 <= c < m and 0 <= c + u[largest] < m:
                count += 1
        assert count <= l * ((m + l - 1) // l) ** 2
        total += count
    return total


def symmetric_chains(h, n):
    chains = [[()]]
    for _ in range(n):
        full = []
        for chain in chains:
            a, b = len(chain) - 1, h - 1
            for layer in range(min(a, b) + 1):
                outer = [chain[layer] + (j,) for j in range(b - layer + 1)]
                outer += [chain[i] + (b - layer,) for i in range(layer + 1, a + 1)]
                full.append(outer)
        chains = full
    return chains


def check_chains(h, n):
    chains = symmetric_chains(h, n)
    counts = Counter(p for chain in chains for p in chain)
    assert len(counts) == h ** n and all(v == 1 for v in counts.values())
    for chain in chains:
        assert sum(chain[0]) + sum(chain[-1]) == n * (h - 1)
        for left, right in zip(chain, chain[1:]):
            assert sum(right) == 1 + sum(left)
            assert all(x <= y for x, y in zip(left, right))
    peak = max(Counter(map(sum, counts)).values())
    assert peak == len(chains)
    assert peak ** 2 * h**2 * n <= 16 * h ** (2*n)
    supports = [[(inner + 1) ** (1 + col % 3) + col
                 for inner in range(h)] for col in range(n)]
    assert max(Counter(map(sum, product(*supports))).values()) <= peak


def main():
    for m in range(2, 10):
        triples = square_law(m, 3)
        energy = sum(count**2 for count in triples)
        assert energy == collisions_by_vector(m)
        assert energy <= 105 * m**4 and max(square_law(m, 6)) <= energy
    for h, n in product(range(2, 8), range(1, 6)):
        check_chains(h, n)
    print("Matched all three-square collision counts for m=2..9.")
    print("Verified all 30 sample chain partitions and antichain peak bounds.")


if __name__ == "__main__":
    main()
