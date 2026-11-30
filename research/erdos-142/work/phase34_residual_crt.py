"""Replay exact ordinary and modular progressions for a weak-height product."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod


def block(core, kernel):
    m = core * kernel
    values = {x: (x % core) ** 2 for x in range(m) if 2 * (x % core) < core}
    zero = 0
    strict = 0
    for y in values:
        hits = 0
        for d in range(m):
            left, right = (y-d) % m, (y+d) % m
            if left not in values or right not in values:
                continue
            gap = values[left] + values[right] - 2 * values[y]
            assert gap >= 0
            if gap == 0:
                assert d % core == 0
                hits += 1
            else:
                strict += 1
        assert hits == kernel
        zero += hits
    return m, values, Fraction(zero, len(values)), strict


def no_three(sites):
    return all((a+c) % 2 or (a+c)//2 not in sites for a,c in combinations(sorted(sites), 2))


def ternary_cap(k):
    points = {0}
    power = 1
    while power < k:
        points |= {x+power for x in points if x+power < k}
        power *= 3
    assert no_three(points)
    return points


def run():
    pairs = [(11,3), (13,5), (17,7)]
    blocks = [block(*b) for b in pairs]
    for (p,k), (m,val,avg,strict) in zip(pairs,blocks):
        print("modulus", m, "sites", len(val), "zero steps per middle", avg,
              "strict oriented rows", strict)
        assert (0, p, 2*p) == tuple(i*p for i in range(3))
        assert all(s*p in val and val[s*p] == 0 for s in range(k))
    modulus = prod(m for m,*_ in blocks)
    base = prod(p for p,_ in pairs)
    kernel = modulus//base
    counts = Counter()
    native = {}
    for x in range(base):
        if all(x % m in val for m,val,_,_ in blocks):
            native[x] = sum(val[x % m] for m,val,_,_ in blocks)
            counts[native[x]] += 1
    level = max(counts,key=counts.get)
    core_sites = {x for x,v in native.items() if v==level}
    for y in core_sites:
        for x in core_sites:
            if (2*y-x) % base in core_sites:
                assert x == y
    prof = ternary_cap(kernel)
    out = {i+base*j for i in core_sites for j in prof}
    assert no_three(out) and max(out) < modulus
    assert prod(len(val) for _,val,_,_ in blocks) == len(native)*kernel
    print("combined modulus", modulus, "product sites", len(native)*kernel, "residual degree", kernel)
    print("full level", level, "sites", len(core_sites)*kernel, "core sites", len(core_sites))
    print("quotient cap", len(prof), "verified integer cap", len(out), "span", max(out)-min(out)+1)


if __name__ == "__main__":
    run()

