"""Exact fixed-size consistency on affine triple orbits at finite test primes."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations

from phase12_primal_verify import Model


def exact_solution(matrix, rhs):
    a = [[Q(x) for x in row] + [y] for row, y in zip(matrix, rhs)]
    for i in range(len(a)):
        pivot = next(j for j in range(i, len(a)) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        scale = a[i][i]
        a[i] = [x / scale for x in a[i]]
        for j in range(len(a)):
            if i != j and a[j][i]:
                multiple = a[j][i]
                a[j] = [x - multiple*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def check(p, k):
    model = Model(p)
    rho = Q(k, p)
    pair = rho*Q(k-1, p-1)
    triple = pair*Q(k-2, p-5)

    @lru_cache(None)
    def orbit_key(sites):
        return min(((c-a)*pow(b-a, -1, p)) % p for a, b, c in permutations(sites))

    legal_keys = sorted({orbit_key((0, 1, t)) for t in range(2, p)
                         if not model.progression((0, 1, t))})
    to_index = dict(zip(legal_keys, range(len(legal_keys))))
    mat = []
    defects = []
    four_moments = {}
    for key in legal_keys:
        counts = [0] * len(legal_keys)
        raw_sum = Q(0)
        for x in range(p):
            if x in (0, 1, key):
                continue
            q = tuple(sorted((0, 1, key, x)))
            if model.progression(q):
                continue
            four_moments[q] = rho**4 * Q(model.raw(q), 16)
            raw_sum += four_moments[q]
            for t in combinations(q, 3):
                counts[to_index[orbit_key(t)]] += 1
        mat.append(counts)
        defects.append((k-3)*triple-raw_sum)
    coeffs = exact_solution(mat, defects)
    fixed = {q: raw + sum(coeffs[to_index[orbit_key(t)]] for t in combinations(q, 3))
             for q, raw in four_moments.items()}
    for key in legal_keys:
        total = sum(fixed.get(tuple(sorted((0, 1, key, x))), 0) for x in range(p)
                    if x not in (0, 1, key))
        assert total == (k-3)*triple
    assert (p-5)*triple == (k-2)*pair and (p-1)*pair == (k-1)*rho
    print(f"p={p}, k={k}, legal triple orbits={len(legal_keys)}: all size equations exact;"
          f" max correction={max(map(abs, coeffs))}")


if __name__ == "__main__":
    for p, k in ((37, 6), (61, 8), (101, 10)):
        check(p, k)
