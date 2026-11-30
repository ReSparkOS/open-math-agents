"""Exact profiles for rounded rows of ordinary progression-free integer sets."""
from collections import Counter
from itertools import combinations
from math import gcd


def cap(a):
    return all((x+z) % 2 or (x+z)//2 not in a for x,z in combinations(a, 2))


def lower(a):
    return sum((x+z) % 2 == 1 and (x+z)//2 in a for x,z in combinations(a, 2))


def reflected(x, y):
    return sum(2*u-v in y for u in x for v in x)


def caps(n):
    def visit(chosen, last):
        yield chosen
        for z in range(last+1, n):
            if all(2*m-z not in chosen for m in chosen):
                yield from visit(chosen | {z}, z)
    yield from visit(frozenset(), -1)


def local_profile(n):
    maxima = {}
    no_neighbours = {}
    total = 0
    for a in caps(n):
        total += 1
        m = len(a)
        x = {v//2 for v in a if v % 2 == 0}
        y = {v//2 for v in a if v % 2 == 1}
        count = lower(a)
        assert count == reflected(x,y) + reflected(y,{v-1 for v in x})
        for left,right in combinations(sorted(a),2):
            mid = (left+right)//2
            if (left+right)%2 and mid in a and right-left>1:
                assert left-1 not in a and right-1 not in a
                if mid+1 in a:
                    assert left+1 not in a and right+1 not in a
        maxima[m] = max(count,maxima.get(m,0))
        if all(v+1 not in a for v in a):
            no_neighbours[m] = max(count,no_neighbours.get(m,0))
    print(f"[0,{n}): {total} caps, by cardinality (size, all, no neighbours)")
    print([(m,maxima[m],no_neighbours.get(m)) for m in sorted(maxima)])


def isolated_witness():
    x = {0,2,3,7,8,10,15,19,21,24,26}
    assert cap(x)
    possible = [{u+t for u in x}-x for t in range(-60,61)]
    y = max(possible, key=lambda s:reflected(x,s))
    assert cap(y) and x.isdisjoint(y)
    k = 10
    b = 2**k
    a = {b*u for u in x} | {b*u+1 for u in y}
    assert cap(a)
    count = reflected(x,y)
    profile = Counter(u+w-2*v for u in a for w in a for v in a)
    assert lower(a) == count and profile[1] == 2*count
    assert gcd(*(u-min(a) for u in a)) == 1
    assert all(profile[t]==0 for t in range(3,b-2))
    assert min(abs(u-v) for u,v in combinations(a,2)) >= b-1
    for depth in range(1,k):
        q = 2**depth
        buckets = {i:{(u-i)//q for u in a if u%q==i} for i in {v%q for v in a}}
        assert all(lower(v)==0 for v in buckets.values())
    print("Isolated witness X =",sorted(x),"Y =",sorted(y))
    print("Integer cap size",len(a),"unordered rounded pairs",count,
          "minimum gap",min(abs(u-v) for u,v in combinations(a,2)))
    print("Ordered defect counts -2..2 =",[profile[t] for t in range(-2,3)],
          "defects 3..1021 = 0; rescaled child counts all zero at depths 1..9.")


def colour_equations():
    source = [{-2,0,3}, {0,1,3,7}, {-3,-2,1,9}]
    assert all(cap(s) for s in source)
    for a,b,c,t in [(1,-2,1,0), (1,1,-1,0), (3,5,-7,1), (-4,3,8,3)]:
        u,v,w=source
        expected=sum(a*x+b*y+c*z==t for x in u for y in v for z in w)
        r=8
        left={2*r*a*x for x in u}
        middle={-r*b*y+r*t+1 for y in v}
        right={2*r*c*z+3 for z in w}
        packed=left|middle|right
        assert cap(packed)
        recovered=sum(x+z-2*y==1 for x in left for y in middle for z in right)
        assert recovered == expected
        print("Three independent caps, coefficients and target",(a,b,c,t),"tagged rows",recovered)


def local_inverse():
    x = [10**i for i in range(32)]
    y = {2*u-v for u in x for v in x if u != v}
    assert cap(y) and len(y)==32*31
    f = reflected(x,y)
    m = len(x)
    assert f*f >= 20*m**3
    # These centers are consecutive elements of X. Verify the common reflected
    # subcap and all four absent defects directly, independently of averaging.
    u,w = x[:2]
    d = w-u
    common = {v for v in x if 2*u-v in y and 2*w-v in y}
    assert 8*len(common)*m**3 >= f*f
    assert d*f*f <= 20*(max(x)+1)*m**3
    residuals = {s+t-2*b for s in common for t in common for b in common}
    assert all(v not in residuals for v in (-4*d,-2*d,2*d,4*d))
    print("Restricted inverse step: |X|, |Y|, F, d, |V| =",m,len(y),f,d,len(common))


if __name__ == "__main__":
    for n in (12,18,22):
        local_profile(n)
    isolated_witness()
    colour_equations()
    local_inverse()
