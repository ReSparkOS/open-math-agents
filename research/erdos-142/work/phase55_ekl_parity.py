"""Exact check of the four-term digit height for EKL Conjecture 2.4."""

import argparse
from itertools import permutations


def alphabet(t):
    return set(range(2 * t + 1)) | {2 * t + 2}


def height(x, t):
    return x * x + 6 * t * (x % 2)


def check_modulus(t):
    modulus = 4 * t + 1
    digits = alphabet(t)
    assert min(height(x, t) for x in digits) >= 0
    assert max(height(x, t) for x in digits) < modulus**2
    ordinary = 0
    wrapped = []
    for x in sorted(digits):
        for step in range(1, modulus):
            row = tuple((x + i * step) % modulus for i in range(4))
            if not digits.issuperset(row):
                continue
            a, b, c, d = row
            gap = height(a, t) + height(d, t) - height(b, t) - height(c, t)
            assert gap > 0, (modulus, row, gap)
            if b - a == c - b == d - c:
                assert gap == 4 * (b - a) ** 2
                ordinary += 1
            else:
                assert gap == 6
                wrapped.append(row)
    exceptional = (3, 2 * t + 2, 0, 2 * t - 1)
    assert set(wrapped) == {exceptional, exceptional[::-1]} and len(wrapped) == 2
    return ordinary, len(wrapped)


def check_boundary_case():
    # Four rows in the four positions; transpose so each word has the same content.
    r = (4, 0, 1, 2)
    s = (0, 2, 4, 1)
    words = list(zip(r, r[::-1], s, s[::-1]))
    assert len(set(words)) == 4
    assert all(set(word) == alphabet(1) for word in words)
    for column in zip(*words):
        a, b, c, d = column
        assert (b - a) % 5 == (c - b) % 5 == (d - c) % 5
    print('m=5: four distinct words of uniform content form a progression:', words)


def check_vector_level():
    # Exhaust every potential vector progression in a small actual height level.
    from collections import defaultdict
    from itertools import product

    t, dimension = 3, 3
    modulus = 4 * t + 1
    buckets = defaultdict(set)
    for word in product(sorted(alphabet(t)), repeat=dimension):
        buckets[sum(height(x, t) for x in word)].add(word)
    total, level = max(sorted(buckets.items()), key=lambda pair: len(pair[1]))
    for a, b in permutations(level, 2):
        c = tuple((2 * y - x) % modulus for x, y in zip(a, b))
        d = tuple((3 * y - 2 * x) % modulus for x, y in zip(a, b))
        assert c not in level or d not in level
    print(f'm={modulus}, n={dimension}: largest level at {total}, {len(level)} vectors; no four-row')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-t', type=int, default=80)
    max_t = parser.parse_args().max_t
    if max_t < 3:
        parser.error('--max-t must be at least 3')
    totals = [0, 0]
    for t in range(3, max_t + 1):
        ordinary, wrapped = check_modulus(t)
        totals[0] += ordinary
        totals[1] += wrapped
        if t in (3, 4, 7, 25, max_t):
            print(f'm={4*t+1}: ordinary={ordinary}, wrapped={wrapped} (both orientations)')
    print(f'{max_t-2} moduli, {totals[0]} ordinary and {totals[1]} wrapped rows verified')
    check_boundary_case()
    check_vector_level()
