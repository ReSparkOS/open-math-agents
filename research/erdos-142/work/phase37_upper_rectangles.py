"""Exact finite checks for rectangles in integer cap reflection graphs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random


def is_cap(points):
    sites = set(points)
    return all(2 * x - y not in sites for x in sites for y in sites if x != y)


def weights(x_sites):
    return Counter(2 * u - v for u in x_sites for v in x_sites)


def best_translate(points):
    reflected = weights(points)
    counts = Counter()
    for z in points:
        for w, weight in reflected.items():
            counts[w - z] += weight
    assert sum(counts.values()) == len(points) ** 3
    shift = max(counts, key=lambda t: (counts[t], -abs(t), -t))
    return {x + shift for x in points}, shift, counts[shift]


def test_small():
    baseline = {0, 2, 3, 7, 8, 10, 15, 19, 21, 24, 26}
    assert is_cap(baseline)
    candidates, shift, baseline_edges = best_translate(baseline)
    m, s = len(baseline), 5
    p = Fraction(s, m)
    x = max(combinations(sorted(baseline), s),
            key=lambda sites: sum(weights(sites)[y] for y in candidates))
    w = weights(x)
    total = sum(w[y] for y in candidates)
    trials = [set(y) for y in combinations(sorted(candidates), s)]
    counts = [sum(w[y] for y in selected) for selected in trials]
    mean = Fraction(sum(counts), len(trials))
    assert mean == p * total
    variance = sum((n - mean) ** 2 for n in counts) / len(trials)
    assert variance <= p * sum(w[y] ** 2 for y in candidates) <= p * s * total

    classes_checked = 0
    for reverse in (False, True):
        for t in range(1, len(x) + 1):
            for selected in combinations(x, t):
                groups = []
                for v in x:
                    labels = {2 * v - u if reverse else 2 * u - v for u in selected}
                    if not labels <= candidates:
                        continue
                    for group in groups:
                        if all(labels.isdisjoint(previous) for previous in group):
                            group.append(labels)
                            break
                    else:
                        groups.append([labels])
                assert len(groups) <= t ** 2
                for group in groups:
                    moment = Fraction(sum(
                        2 ** sum(labels <= y for labels in group) for y in trials
                    ), len(trials))
                    assert moment <= (1 + p ** t) ** len(group)
                    classes_checked += 1

    def largest_rectangle(selected):
        areas = [0]
        for k in range(2, s + 1):
            for us in combinations(x, k):
                common = sum(all(2 * u - v in selected for u in us) for v in x)
                if common >= 2:
                    areas.append(k * common)
        return max(areas)

    finalists = [(largest_rectangle(y), -edges, sorted(y))
                 for y, edges in zip(trials, counts) if edges >= mean / 2]
    area, neg_edges, y = min(finalists)
    encoded = {4 * u for u in x} | {4 * v + 1 for v in y}
    assert is_cap(encoded)
    rounded = sum((a + b) % 2 and (a + b) // 2 in encoded
                  for a, b in combinations(encoded, 2))
    assert rounded == -neg_edges
    print(f"Small fixture: baseline {m}, shift {shift}, baseline edges {baseline_edges}, "
          f"X={x}, Y={y}, edges={rounded}, largest two-sided rectangle={area}")
    print(f"All {len(trials)} samples: mean={mean}, variance={variance}, "
          f"checked exponential moments on {classes_checked} classes.")


def test_moderate():
    rng = Random(142)
    tiny = [0, 2, 3, 7, 8, 10, 15, 19, 21, 24, 26]
    base = {a + 61 * b for a in tiny for b in tiny}
    assert is_cap(base)
    candidates, shift, before = best_translate(base)
    x = sorted(rng.sample(sorted(base), 43))
    y = set(rng.sample(sorted(candidates), 43))
    matrix = [[2 * u - v in y for v in x] for u in x]
    edges = sum(map(sum, matrix))
    maxima = []
    for rows in (matrix, list(zip(*matrix))):
        maxima.append(max(sum(a and b for a, b in zip(left, right))
                          for left, right in combinations(rows, 2)))
    encoded = {4 * u for u in x} | {4 * v + 1 for v in y}
    assert is_cap(encoded)
    assert edges == sum((a + b) % 2 and (a + b) // 2 in encoded
                        for a, b in combinations(encoded, 2))
    print(f"Seed 142: baseline {len(base)}, shift={shift}, edges before thinning={before}, "
          f"s={len(x)}, mixed edges={edges}, maximum pair neighborhoods={maxima}.")


def tournament(k, edges, bits):
    radix = 10 * k ** 4 + 1
    u = [sum(radix ** (j - 1) * i ** j for j in range(1, 5)) for i in range(1, k + 1)]
    x = set(u) | {2 * v for v in u}
    arrows = {(j, i) if bit else (i, j) for (i, j), bit in zip(edges, bits)}
    y = {0} | {2 * (u[i] - u[j]) for i, j in arrows}
    assert len(x) == 2 * k and len(y) == 1 + len(edges)
    assert is_cap(x) and is_cap(y)
    for i in range(k):
        for j in range(k):
            assert (2 * u[i] - 2 * u[j] in y) == (i == j or (i, j) in arrows)


def test_tournaments():
    edges = list(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        tournament(4, edges, [(mask >> j) & 1 for j in range(len(edges))])
    k = 13
    edges = list(combinations(range(k), 2))
    rng = Random(142)
    for bits in ([0] * len(edges), [(j - i) > k // 2 for i, j in edges],
                 [rng.randrange(2) for _ in edges]):
        tournament(k, edges, bits)
    print("All 64 four-vertex tournaments and three 13-vertex tournaments "
          "realized exactly with integer caps; largest induced diagonal submatching is one.")


if __name__ == "__main__":
    test_small()
    test_moderate()
    test_tournaments()
