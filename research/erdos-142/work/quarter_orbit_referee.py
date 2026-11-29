"""Referee (Z/4)^d optima using Cayley cliques, Bellman upper bounds and lifted triples.

Run with normal Python assertions. Only the standard library is required.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys


def clique_number(allowed, n):
    # Translate a largest clique to contain 0. Build the remaining clique
    # one vertex at a time, removing all of its incompatible neighbours.
    vertices = [x for x in range(1, n) if allowed & (1 << x)]
    neighbours = {x: sum(1 << y for y in vertices
                         if x != y and allowed & (1 << (x ^ y))) for x in vertices}
    @lru_cache(None)
    def extend(candidates):
        if not candidates:
            return 0
        bit = candidates & -candidates
        vertex = bit.bit_length() - 1
        remaining = candidates ^ bit
        return max(extend(remaining), 1 + extend(remaining & neighbours[vertex]))
    return 1 + extend(allowed)


def verify(case):
    d = case["dimension"]
    n = 2**d
    score = case["score"]
    assert len(score) == 2**n and score[0] == 0
    assert all(type(v) is int for v in score)
    omega = [clique_number(2*s, n) for s in range(2**(n-1))]
    comparisons = 0
    for p in range(n):
        translates = [0]*(2**n)
        for prefix in range(1, 2**n):
            low = prefix & -prefix
            q = low.bit_length() - 1
            translates[prefix] = translates[prefix-low] | (1 << (q ^ p))
        for prefix, allowed in enumerate(translates):
            if prefix & (1 << p):
                continue
            assert score[prefix | (1 << p)] >= score[prefix] + omega[allowed // 2]
            comparisons += 1
    hs = case["base_heights"]
    masks = case["tag_masks"]
    assert len(masks) == len(hs) == n
    assert all(0 < mask < 2**n for mask in masks) and all(type(h) is int for h in hs)
    h = {}
    for p, mask in enumerate(masks):
        for v in range(n):
            if mask & (1 << v):
                point = tuple(((p >> i) & 1) + 2*((v >> i) & 1) for i in range(d))
                h[point] = hs[p]
    assert len(h) == score[-1] == case["optimum"]
    centres = {}
    for y in h:
        centres.setdefault(tuple(2*t % 4 for t in y), []).append(y)
    rows = 0
    for x,z in combinations_with_replacement(h, 2):
        for y in centres.get(tuple((a+b) % 4 for a,b in zip(x,z)), []):
            assert h[x]+h[z]-2*h[y] >= int(x != z)
            rows += 1
    # A three-tag subset can always be completed to a plane without new differences.
    for a,b,c in combinations(range(n),3):
        plane = {a,b,c,a^b^c}
        assert len(plane) == 4 and {i^j for i,j in combinations(plane,2)} == {a^b,a^c,b^c}
    thick = Fraction(len(h),8**d)
    print(f"d={d} optimum={len(h)} product={3**d} Bellman_bounds={comparisons} "
          f"triple_rows={rows} witness_cap={max(h.values())-min(h.values())} "
          f"certified_volume={thick} squared_volume_over_squared_record={thick**2/Fraction(7,24)**d}")


if __name__ == "__main__":
    cases = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
    assert [r["dimension"] for r in cases] == list(range(1,5))
    for case in cases:
        verify(case)
