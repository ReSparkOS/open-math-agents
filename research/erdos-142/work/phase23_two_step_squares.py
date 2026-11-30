"""Check the two-shift inequality on each normalized integer cap up to a chosen length."""
import argparse
from collections import Counter
from itertools import combinations


def descendants(points, forbidden, start, length):
    yield points
    for site in range(start, length):
        if site in forbidden:
            continue
        blocked = forbidden | {2 * site - x for x in points}
        # Every new maximum can only create a progression as its last endpoint.
        yield from descendants(points + (site,), blocked, site + 1, length)


def masks(points, length):
    membership = sum(1 << x for x in points)
    return [membership & (membership >> d) for d in range(length)]


def check_example():
    sites = (0, 3, 4, 7, 20, 21, 23, 24)
    assert not any(z != x and z + x == 2*y
                   for x in sites for y in sites for z in sites)
    left = masks(sites, 25)
    assert (left[1].bit_count(), left[3].bit_count()) == (3, 4)
    assert (left[1] & (left[1] >> 3)).bit_count() == 1
    assert 3 + 4 - 3 * len(sites) // 4 == 1


def run(length):
    counts = Counter()
    for sites in descendants((0,), set(), 1, length):
        left = masks(sites, length)
        size = len(sites)
        counts['normalized sets'] += 1
        for d, e in combinations((i for i in range(1, length) if left[i]), 2):
            cd, ce = left[d].bit_count(), left[e].bit_count()
            squares = (left[d] & (left[d] >> e)).bit_count()
            gap = 4 * squares - 4 * (cd + ce) + 3 * size
            assert gap >= 0, (sites, d, e)
            counts['shift pairs with positive overlaps'] += 1
            if 4 * (cd + ce) > 3 * size:
                counts['forced positive square'] += 1
            if gap == 0:
                counts['equality'] += 1
                if squares:
                    counts['equality with a square'] += 1
    return counts


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--length', type=int, default=22)
    args = cli.parse_args()
    check_example()
    report = run(args.length)
    print(f'Intervals [0,{args.length}); all sets translated to have minimum 0.')
    for key, value in report.items():
        print(f'{key}: {value}')

