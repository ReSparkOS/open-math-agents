"""Enumerate integer 3AP-free sets and their two ternary cut ranks on [0,27)."""
from collections import Counter
from itertools import product


def stopping_set_rank(columns):
    """Minimum rational rank of any 3-row matrix with these column supports."""
    used = set(columns) - {0}
    if not used:
        return 0
    if len(used) == 1:
        return 1
    for relation in range(1, 8):
        if all((relation & mask).bit_count() != 1 for mask in used):
            return 2
    return 3


def rank_f2(columns):
    rows = {}
    for vector in columns:
        while vector:
            i = vector.bit_length()
            if i not in rows:
                rows[i] = vector
                break
            vector ^= rows[i]
    return len(rows)


def peel_rank(columns):
    """Largest triangular minor, checking all row orders and subsets."""
    from itertools import permutations
    for k in (3, 2, 1):
        for order in permutations(range(3), k):
            if all(any(c & (1 << i) and not any(c & (1 << j) for j in order[a+1:])
                       for c in columns) for a, i in enumerate(order)):
                return k
    return 0


def check_rank_formula():
    for active in range(1 << 7):
        columns = [u for u in range(1, 8) if active & (1 << (u-1))]
        assert stopping_set_rank(columns) == peel_rank(columns)
        assert stopping_set_rank(columns) <= rank_f2(columns)


def enumerate_sets():
    n = 27
    # For this largest endpoint, each mask contains the two smaller sites.
    forbidden = [[(1 << (v-2*d)) | (1 << (v-d)) for d in range(1, v//2+1)]
                 for v in range(n)]
    order = list(product(range(4), repeat=2))
    best = {pair: -1 for pair in order}
    frequency = Counter()
    witness = {}
    total = Counter()
    digits = [0]*9
    tails = [0]*9
    def visit(start, mask, length):
        a, b = stopping_set_rank(digits), stopping_set_rank(tails)
        pair = (a, b)
        total[length] += 1
        if length > best[pair]:
            best[pair], frequency[pair], witness[pair] = length, 0, mask
        if length == best[pair]:
            frequency[pair] += 1
        for v in range(start, n):
            if any(mask & f == f for f in forbidden[v]):
                continue
            c, r = divmod(v, 9)
            s, h = divmod(v, 3)
            digits[r] ^= 1 << c
            tails[s] ^= 1 << h
            visit(v+1, mask | (1 << v), length+1)
            digits[r] ^= 1 << c
            tails[s] ^= 1 << h
    visit(0, 0, 0)
    for pair in order:
        if pair not in witness:
            continue
        w = witness[pair]
        pts = [i for i in range(n) if w & (1 << i)]
        assert all(x == z or (x+z) % 2 or (x+z)//2 not in pts for x in pts for z in pts)
        assert len(pts) <= (max(1, pair[0])*max(1, pair[1]))*(2**3)
        print(pair, best[pair], frequency[pair], pts)
    print("sets", sum(total.values()), "maximum", max(total), "maximizers", total[max(total)])


if __name__ == "__main__":
    check_rank_formula()
    enumerate_sets()
