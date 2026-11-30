"""Check midpoint colors and the exact averaged counting bound on a torus."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def patch(x, y):
    # Take a bounding rectangle and discard a concentric rectangular hole.
    if not (1 <= x < 16 and 2 <= y < 17):
        return None
    if x < 5:
        return 0
    if x >= 12:
        return 1
    if y < 7:
        return 2
    if y >= 12:
        return 3
    return None


def trial(modulus, length, step):
    visits_total = 0
    rows_total = 0
    forced_total = 0
    second_moment = 0
    non_empty_colors = Counter()
    for offset in product(range(modulus), repeat=2):
        groups = defaultdict(list)
        visits = set()
        for index in range(length):
            lifts = [divmod(x + index * dx, modulus) for x, dx in zip(offset, step)]
            region = patch(lifts[0][1], lifts[1][1])
            if region is not None:
                color = (region, index % 2, lifts[0][0] % 2, lifts[1][0] % 2)
                groups[color].append(index)
                visits.add(index)
        forced = set()
        for sites in groups.values():
            for a, c in combinations(sites, 2):
                assert (a + c) % 2 == 0 and (a + c) // 2 in visits
                forced.add((a, c))
        pairs = {(a, c) for a, c in combinations(sorted(visits), 2)
                 if (a + c) % 2 == 0 and (a + c) // 2 in visits}
        assert forced <= pairs
        assert len(visits) ** 2 <= 32 * (len(visits) + 2 * len(forced))
        visits_total += len(visits)
        rows_total += len(pairs)
        forced_total += len(forced)
        second_moment += len(visits) ** 2
        non_empty_colors[len(groups)] += 1
    pixels = modulus ** 2
    mass = Fraction(visits_total, pixels * length)
    assert mass == Fraction(sum(patch(x, y) is not None
                                for x, y in product(range(modulus), repeat=2)), pixels)
    assert visits_total ** 2 <= pixels * second_moment <= pixels * 32 * (2 * rows_total + visits_total)
    print("slope", step, "denominator", modulus, "length", length, "pixels", pixels,
          "mass", mass, "mean rows per visit", Fraction(rows_total, visits_total),
          "forced pairs", forced_total, "all rows", rows_total,
          "range of used color counts", (min(non_empty_colors), max(non_empty_colors)))


if __name__ == "__main__":
    for direction in [(3, 7), (1, -4), (0, 0)]:
        trial(19, 69, direction)

