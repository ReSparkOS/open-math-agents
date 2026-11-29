"""Upper bounds for an arbitrary planar upper layer over a punctured EHPS tile."""
from itertools import combinations, product
from fractions import Fraction

from phase9_box_charging import tile_sites


def ternary_cap_sizes():
    lines = []
    for a, b, c in combinations(range(9), 3):
        if (a//3 + b//3 + c//3) % 3 == (a+b+c) % 3 == 0:
            lines.append((1 << a) | (1 << b) | (1 << c))
    caps = [0] * 512
    for mask in range(1, 512):
        if any(mask & row == row for row in lines):
            caps[mask] = max(caps[mask ^ (1 << j)] for j in range(9) if mask >> j & 1)
        else:
            caps[mask] = mask.bit_count()
    assert len(lines) == 12 and max(caps) == 4
    return caps


def local_choices(points, offset):
    # Each input site has the form offset+2*(i,j), with i,j modulo six.
    # Pack the 36 output colours in four consecutive nine-bit sections.
    m = len(points)
    costs = {}
    bit_index = lambda a, b: 9*(2*(a%2)+b%2)+3*(a%3)+b%3
    rows = [[1 << bit_index(offset[0]+x+a, offset[1]+y+b) for a,b in points]
            for x,y in points]
    sums = [0]*(1 << m)
    for keep in range(1 << m):
        if keep:
            previous = keep & (keep-1)
            j = (keep ^ previous).bit_length()-1
            current = sums[previous]
            others = keep
            while others:
                bit = others & -others
                current |= rows[j][bit.bit_length()-1]
                others ^= bit
            sums[keep] = current
        absent = ((1<<36)-1) ^ sums[keep]
        d = m-keep.bit_count()
        if absent not in costs or d < costs[absent]:
            costs[absent] = d
    return costs


def phase_groups(u,v):
    sites = tile_sites(12, u, v)
    groups = []
    for offset in product(range(2),repeat=2):
        points = [(x//2,y//2) for x,y in sites if (x%2,y%2) == offset]
        groups.append(local_choices(points, offset))
    return groups


def pair_bound(groups, exact=True):
    import numpy as np
    caps = np.array(ternary_cap_sizes(), dtype=np.int16)
    weight = {}
    for a,b in combinations(range(4),2):
        idx = np.asarray(list(groups[b]), dtype=np.int64)
        d = np.asarray(list(groups[b].values()), dtype=np.int16)
        best = -100
        for support, cost in groups[a].items():
            both = support & idx
            hits = sum(caps[(both >> p) & 511] for p in (0,9,18,27))
            best = max(best, int((2*hits-3*(d+cost)).max()))
        weight[a,b] = best
    ub, b = min((weight[0,b] + weight[tuple(i for i in range(1,4) if i != b)], b)
                for b in (1,2,3))
    if not exact:
        return ub, weight
    split = [(0,b),tuple(i for i in range(1,4) if i!=b)]
    def possible(pair, min_score):
        a,b = pair
        idx = np.asarray(list(groups[b]), dtype=np.int64)
        d = np.asarray(list(groups[b].values()), dtype=np.int16)
        candidates = {}
        for support, cost in groups[a].items():
            both = support & idx
            hits = sum(caps[(both >> p) & 511] for p in (0,9,18,27))
            extra = 2*hits-3*(d+cost)
            for j in np.flatnonzero(extra >= min_score):
                k = int(both[j])
                c = int(d[j]) + cost
                if k not in candidates or c < candidates[k]:
                    candidates[k] = c
        return candidates
    aa = possible(split[0], -weight[split[1]])
    bb = possible(split[1], -weight[split[0]])
    print('retained paired choices', len(aa), len(bb), flush=True)
    idx = np.asarray(list(bb),dtype=np.int64)
    d = np.asarray(list(bb.values()),dtype=np.int16)
    best = -100
    for support, cost in aa.items():
        both = support & idx
        hits = sum(caps[(both >> p) & 511] for p in (0,9,18,27))
        best = max(best, int((4*hits-3*(d+cost)).max()))
    return best, ub, weight


if __name__ == '__main__':
    for u,v in ((1,2),(6,1),(4,8),(8,7)):
        groups = phase_groups(u,v)
        print((u,v), [len(x) for x in groups], pair_bound(groups), flush=True)
