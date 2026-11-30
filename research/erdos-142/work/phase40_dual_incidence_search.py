"""Upper-bound rounded incidences by exact branching on their affine equations.

No SMT solver or coordinate diameter. A branch only fails on an explicit forced
order, integrality, cap, excluded-incidence, or cardinality contradiction.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd
from sys import argv


def search(m, target):
    rows = [(i, j, k) for k in range(1, m) for j in range(k)
            for i in range(j + 1) if i < j or k == i+1]
    rows.sort(key=lambda row: (row[0] == row[1], -row[2]+row[0], row))
    stats = Counter()

    def branch(a, denom, rejected):
        stats["nodes"] += 1
        for v in a:
            if v[0] % gcd(denom, *v[1:]):
                stats["integer"] += 1
                return
        for i, j in combinations(range(m), 2):
            if a[i][1:] == a[j][1:]:
                gap = a[j][0] - a[i][0]
                if gap < (j-i)*denom or gap % denom:
                    stats["order or integer"] += 1
                    return
        possible = {}
        known = set()
        for idx, (i, j, k) in enumerate(rows):
            form = tuple(x - 2*y + z for x, y, z in zip(a[i], a[j], a[k]))
            constant = form[0]
            div = gcd(*form[1:]) if len(form) > 1 else 0
            pair = (i, k)
            if div == 0:
                if (i != j and constant == 0) or (constant == denom and idx in rejected):
                    stats["cap or excluded"] += 1
                    return
                if constant == denom:
                    known.add(pair)
            elif idx not in rejected and (constant-denom) % div == 0:
                possible[idx] = (pair, (constant-denom, *form[1:]))
        if len(known) >= target:
            raise ArithmeticError(("unresolved feasible incidence pattern", m, target, a, denom))
        active = [idx for idx, (pair, _) in possible.items() if pair not in known]
        if len(known | {possible[idx][0] for idx in active}) < target:
            stats["count"] += 1
            return
        # Branch on the first additional equation that holds. Excluding all
        # remaining equations gives only the already forced edges.
        previous = set(rejected)
        remaining = Counter(possible[idx][0] for idx in active)
        for idx in active:
            if len(known) + len(remaining) < target:
                break
            pair, equation = possible[idx]
            remaining[pair] -= 1
            if not remaining[pair]:
                del remaining[pair]
            pivot = next(j for j in range(1, len(equation)) if equation[j])
            c = equation[pivot]
            sign = 1 if c > 0 else -1
            ndenom = abs(c) * denom
            new = tuple(tuple(sign * (c * val - v[pivot]*equation[j])
                              for j, val in enumerate(v) if j != pivot) for v in a)
            common = gcd(ndenom, *(v for p in new for v in p))
            branch(tuple(tuple(x//common for x in p) for p in new), ndenom//common, previous)
            previous.add(idx)
        return

    for tail in product((0, 1), repeat=m-1):
        parity = (0, *tail)
        if sum(parity) * (m-sum(parity)) < target:
            continue
        # Every anchored integer model appears for exactly one parity pattern,
        # with a_i=parity_i+2*t_i, t_i integral. Entry zero is the constant.
        initial = tuple((b, *(2 * int(i == j) for j in range(1, m)))
                        for i, b in enumerate(parity))
        branch(initial, 1, set())
    return stats


if __name__ == "__main__":
    lower = [(), (), (0, 1), (0, 1, 3), (0, 1, 3, 4), (0, 1, 3, 4, 9),
             (0, 4, 6, 7, 9, 13), (0, 4, 6, 7, 9, 13, 15),
             (0, 4, 6, 7, 9, 13, 15, 27), (0, 4, 6, 7, 9, 13, 15, 16, 27)]
    for m in range(int(argv[2]) if len(argv) > 2 else 2, int(argv[1]) + 1 if len(argv) > 1 else 8):
        witness = lower[m]
        assert len(witness) == m
        assert all((x+z) % 2 or (x+z)//2 not in witness for x,z in combinations(witness, 2))
        k = sum((x+z) % 2 and (x+z)//2 in witness for x,z in combinations(witness, 2))
        print(f"m={m}: W={k} attained by {witness}; W >= {k+1} excluded",
              sorted(search(m, k+1).items()), flush=True)
