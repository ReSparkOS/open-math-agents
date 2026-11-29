"""Exact search over F2 for low-slice-rank, unordered integer-AP witnesses."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from sys import argv


@lru_cache(None)
def quotient_maps(n, rank):
    """Quotient by each possible rank-dimensional kernel in reduced echelon form."""
    result = []
    for pivots in combinations(range(n), rank):
        free = sorted(set(range(n)) - set(pivots))
        entries = [(i, j) for i in pivots for j in free if i < j]
        for mask in range(1 << len(entries)):
            q = [0] * n
            for j, f in enumerate(free):
                q[f] = 1 << j
            for pos, (i, j) in enumerate(entries):
                if mask & (1 << pos):
                    q[i] |= q[j]
            result.append(tuple(q))
    return tuple(result)


def basis_bits(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value ^= bit


@lru_cache(None)
def two(a, b, db):
    return sum(b << (i * db) for i in basis_bits(a))


def rank_search(n):
    support = [p for x in range(n) for d in range(1, (n-1-x)//2+1)
               for p in permutations((x, x+d, x+2*d))]
    tested = 0
    for dims in combinations_with_replacement(range(n), 3):
        if sum(dims) != n-1:
            continue
        da, db, dc = (n-r for r in dims)
        for a, b, c in product(*(quotient_maps(n, r) for r in dims)):
            tested += 1
            def image(i, j, k):
                return two(two(a[i], b[j], db), c[k], dc)

            target = 0
            for i in range(n):
                target ^= image(i, i, i)
            basis = {}
            for s, (i, j, k) in enumerate(support):
                v, indices = image(i, j, k), 1 << s
                while v:
                    pivot = v.bit_length()
                    if pivot not in basis:
                        basis[pivot] = (v, indices)
                        break
                    u, patch = basis[pivot]
                    v ^= u
                    indices ^= patch
            choice = 0
            while target and target.bit_length() in basis:
                u, patch = basis[target.bit_length()]
                target ^= u
                choice ^= patch
            if target == 0:
                witness = [support[i] for i in basis_bits(choice)]
                return tested, (dims, (a, b, c), witness)
    return tested, None


if __name__ == '__main__':
    for size in map(int, argv[1:]):
        checked, result = rank_search(size)
        print(f'N={size} quotient triples tested={checked}: {result}', flush=True)
