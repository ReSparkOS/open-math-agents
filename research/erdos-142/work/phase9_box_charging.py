"""Integer pair-packing certificates on translated grids for boxed sumset holes."""
from collections import Counter
from fractions import Fraction
from itertools import product
import argparse


def tile_sites(q, us, vs):
    """Sample coordinates (i + us/10, j + vs/10)/q. No site is on an edge."""
    sites = set()
    for i, j in product(range(q), repeat=2):
        x, y = 10 * i + us, 10 * j + vs
        side = 10 * q
        lower = 2 * x > side and 2 * side < 3 * (x+y) and 6 * (x+y) < 7 * side
        upper = 7 * side < 6 * (x+y) and 12 * (x+y) < 17 * side
        right = 2 * x > side and 2 * y < side
        left = 2 * x < side and 2 * y > side and 2 * (2*x+y) > 3 * side
        if lower or (upper and (right or left)):
            sites.add((i, j))
    return sorted(sites)


def witnesses(q, sites):
    pairs = [[] for _ in range(q*q)]
    for i, (x, y) in enumerate(sites):
        for j in range(i, len(sites)):
            a, b = sites[j]
            pairs[((x+a) % q)*q + (y+b) % q].append((i,j))
    return pairs


def certify(indices, pairs, site_count, capacity):
    """A selected sum forces deletion at one of its assigned endpoints."""
    degrees = [0] * site_count
    missed = 0
    for k in sorted(indices, key=lambda k: (len(pairs[k]), k)):
        best = None
        for i, j in pairs[k]:
            di, dj = degrees[i], degrees[j]
            peak = max(di, dj)
            if peak >= capacity:
                continue
            cost = (peak, di + (dj if i != j else -1), i, j)
            if best is None or cost < best:
                best = cost
        if best is None:
            missed += 1
        else:
            i, j = best[-2:]
            degrees[i] += 1
            if i != j:
                degrees[j] += 1
    assert max(degrees) <= capacity
    return missed


def check(q, capacity):
    assert q > 0 and q % 12 == 0
    results = []
    for u, v in ((1,2), (6,1), (4,8), (8,7)):
        sites = tile_sites(q, u, v)
        pairs = witnesses(q, sites)
        misses = Counter()
        for x, y in product(range(q), repeat=2):
            indices = [((x+a) % q)*q + (y+b) % q
                       for a, b in product(range(q//2), repeat=2)]
            missed = certify(indices, pairs, len(sites), capacity)
            misses[missed] += 1
        results.append(max(misses))
        print(q, (u, v), len(sites), sorted(misses.items()), flush=True)
    return Fraction(sum(results), 4*q*q)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('side', type=int, default=12, nargs='?')
    parser.add_argument('--capacity', type=int, default=3)
    args = parser.parse_args()
    print('Excess area at most', check(args.side, args.capacity))
