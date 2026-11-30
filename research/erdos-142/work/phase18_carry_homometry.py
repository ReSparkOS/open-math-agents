"""Exact integer verification of the radix-45 carry counting and ambiguity."""
from collections import Counter
from itertools import product

P = frozenset([0,1,3,12,13,15,19,20,22])
Q = frozenset([0,1,3,7,8,10,19,20,22])
BASE = 45


def sums(a, b):
    return {x+y for x in a for y in b}


def orders(digits, depth):
    result = [{0}]
    for _ in range(depth):
        result.append(sums(result[-1], digits))
    return result


def join(low, high):
    return {x+BASE*y for x in low for y in high}


def matrix(h):
    out = []
    for a in (h, sums(h, {0,1})):
        fibres = [{(x-r)//BASE for x in a if x%BASE == r} for r in range(BASE)]
        assert all(v <= {0,1} for v in fibres)
        out.append(tuple(sum(len(v) == n for v in fibres) for n in (1,2)))
    return tuple(out)


def vector(z):
    return len(z), len(sums(z,{0,1}))


def apply(m, v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in m)


def run():
    ps, qs = orders(P, 5), orders(Q, 5)
    for j in range(1,5):
        mp, mq = matrix(ps[j]), matrix(qs[j])
        assert mp == mq
        # Check the recurrence on high fibres with collisions, holes and signs.
        for mask in range(1 << 7):
            z = {i-3 for i in range(7) if mask & (1 << i)}
            assert apply(mp, vector(z)) == vector(join(ps[j], z)) == vector(join(qs[j], z))
        print(f"order {j}: matrix {mp}, all 128 high subsets passed")
    assert ps[5] == qs[5] == set(range(111))-{109}

    rows = list(product(P, repeat=3))
    delta = {x+z-2*y:(x,y,z) for x,y,z in rows}
    for b in range(23,45):
        d = b if b in delta else -b
        t = tuple(x+b*y for x,y in zip(delta[d],delta[-d//b]))
        assert len(set(t)) == 3 and t[0]+t[2] == 2*t[1]
    print("bases 23 through 44 all admit an actual two-digit progression")

    high = {0,1,3,4}
    high_sums = orders(high,5)
    masks = list(product((0,1), repeat=2))
    actual = []
    for mask in masks:
        low, mid = [(P,Q)[i] for i in mask]
        a = join(low, join(mid, high))
        differences = Counter(x-y for x in a for y in a)
        ordered = sum(2*y-x in a for x in a for y in a)
        assert ordered == 4*9**(2-sum(mask))*13**sum(mask)
        sumsets = [
            join((ps,qs)[mask[0]][j], join((ps,qs)[mask[1]][j],high_sums[j]))
            for j in range(1,6)
        ]
        actual.append((differences, tuple(map(len,sumsets)), sumsets[-1]))
        print(f"mask {mask}, size {len(a)}, proper ordered {ordered-len(a)}, "
              f"sumset sizes {tuple(map(len,sumsets))}")
    assert all(z == actual[0] for z in actual)


if __name__ == "__main__":
    run()

