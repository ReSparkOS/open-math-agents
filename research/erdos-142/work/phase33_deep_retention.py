"""Exact Haar example for convex regions with different short-return directions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

M = 37
N = 37
POINTS = tuple(product(range(M), repeat=2))
H = frozenset((x, y) for x, y in POINTS if 2 <= x < 29 and 0 <= y < 4)
V = frozenset((x, y) for x, y in POINTS if 31 <= x < 35 and 5 <= y < 32)


def translated(cells, j):
    return frozenset(((x+j) % M, (y+9*j) % M) for x, y in cells)


@lru_cache(None)
def cap(mask):
    """Branch on one actual ordinary three-term progression."""
    for d in range(1, (mask.bit_length()+1)//2):
        left = mask & (mask >> d) & (mask >> (2*d))
        if left:
            bit = left & -left
            return max(cap(mask ^ (bit << (t*d))) for t in range(3))
    return mask.bit_count()


def bounded(cells, step, length):
    # A Haar-uniform continuous offset is equally likely to belong to any
    # 1/M-by-1/M pixel; every pixel gives an identical entire visit word.
    shifts = [translated(cells, -step*i) for i in range(length)]
    rows = [len(range(j, N, step)) for j in range(step)]
    blocks = sum(r//length for r in rows)
    remainders = N-blocks*length
    exact = sum(cap(sum(1 << i for i, hit in enumerate(shifts) if z in hit)) for z in POINTS)
    assert exact <= cap((1 << length)-1)*len(set.union(set(), *shifts))
    bound = blocks*exact
    return F(bound+remainders*len(cells), M*M)


def best_avg(cells):
    total = 0
    shifts = [translated(cells, -i) for i in range(N)]
    for z in POINTS:
        mask = sum(1 << i for i, hit in enumerate(shifts) if z in hit)
        total += cap(mask)
    return F(total, M*M)


def centered(z):
    return (z+M//2) % M - M//2


def homothety(cells, wh):
    scales = []
    for j in range(1, 10):
        t = max(F(abs(centered(j)), wh[0]), F(abs(centered(9*j)), wh[1]))
        overlap = len(cells & translated(cells, j))
        if t < 1:
            assert overlap >= len(cells)*(1-t)**2
        scales.append((t, j))
    return scales


def main():
    assert not H & V and len(H) == len(V) == 108
    hs, vs = homothety(H, (27, 4)), homothety(V, (4, 27))
    print("Minimum homothety scales (scale,step):", min(hs), min(vs))
    assert min(hs) == (F(1, 4), 4) and min(vs) == (F(1, 3), 1)
    assert all(max(h[0], v[0]) > F(1, 3) for h, v in zip(hs, vs))
    actual = [best_avg(S) for S in (H, V, H|V)]
    print("Exact expected retained counts, horizontal/vertical/union:", *actual)
    assert actual[2] <= sum(actual[:2])
    by_step = []
    for cells, opt in zip((H, V), actual[:2]):
        candidates = []
        for j in range(1, 10):
            choices = [bounded(cells, j, t) for t in range(3, 13)]
            assert min(choices) >= opt
            candidates.append(min(choices))
        by_step.append(candidates)
    separate = sum(map(min, by_step))
    common = min(map(sum, zip(*by_step)))
    assert actual[2] <= separate < common
    print("Bounds with distinct steps and with the best common step:", separate, common)
    print("Checked all 1369 offset pixels, representing Haar measure exactly.")


if __name__ == "__main__":
    main()
