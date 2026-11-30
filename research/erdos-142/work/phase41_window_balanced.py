"""Exact deterministic fair-word cap, including all correction clusters."""

from collections import Counter
from itertools import product


def cap(a, modulus=None):
    return all((2*y-x if modulus is None else (2*y-x)%modulus) not in a
               for x in a for y in a if x!=y)


def rows(a):
    return {(x,(x+z-1)//2,z) for x in a for z in a if x<z and (x+z)%2 and (x+z-1)//2 in a}


def ternary(index):
    value = 0
    place = 1
    while index:
        value += place*(index%2)
        place *= 3
        index //= 2
    return value


def transversal(b):
    # A small explicit cap for the finite tests. The proof uses a Behrend seed.
    greedy = set()
    for x in range(b//2):
        if cap(greedy | {x},b):
            greedy.add(x)
    uncovered = set(range(b))
    colors = {}
    index = 0
    while uncovered:
        hit = max(({(x+t)%b for x in greedy} & uncovered for t in range(b)),key=len)
        for x in hit:
            colors[x] = ternary(index)
        index += 1
        uncovered -= hit
    f = [a+3*b*colors[a] for a in range(b)]
    assert cap(set(f)) and all(f[a]%b==a for a in range(b))
    return f, max(colors.values())+1


def run(k, seed, full):
    b = 2**(k+1)
    f,s = transversal(b)
    n = max(seed)+1
    choices = range(-6*s,6*s+1)
    J = 16*b*(s+1)
    d = 2*n+4
    H = 1024*J*(n+1)
    labels = {j:ternary(i) for i,j in enumerate(choices)}
    assert cap(set(labels.values())) and H%b==0
    base = rows(seed)
    ordered = {(x,y,z) for u,y,v in base for x,z in [(u,v),(v,u)]}
    assert ordered
    points = set()
    captured = set()
    by_seed = {r:Counter() for r in ordered}
    for j in choices:
        offset = H*labels[j]
        maps = (
            {(x,a):33*(J*x+f[a]) for x in seed for a in range(b)},
            {(y,a):33*(J*(y+d)+f[a])+4 for y in seed for a in range(b)},
            {(z,a):33*(J*(z-1+2*d)+f[a]-j*b)+9 for z in seed for a in range(b)})
        block = set().union(*(set(chart.values()) for chart in maps))
        assert len(block)==3*b*len(seed) and cap(block)
        assert min(block)>=0 and 2*max(block)+1<H
        local = set()
        for x,y,z in ordered:
            for a,mid in product(range(b),repeat=2):
                c = (2*mid-a)%b
                if f[a]+f[c]-2*f[mid] != j*b:
                    continue
                triple = (maps[0][x,a],maps[1][y,mid],maps[2][z,c])
                local.add(triple)
                left, m, _ = triple
                by_seed[x,y,z][(m-left)%b,(offset+m)%b] += 1
        assert local == rows(block)
        captured |= {tuple(v+offset for v in triple) for triple in local}
        points |= {offset+x for x in block}
    assert len(captured)==b*b*len(ordered)
    assert all(len(c)==b*b and set(c.values())=={1} for c in by_seed.values())
    if full:
        assert cap(points) and rows(points)==captured
    for t in range(b):
        hist = Counter()
        for x,y,z in captured:
            pattern = tuple((x+t)//(2<<i)+(z+t)//(2<<i)==2*((y+t)//(2<<i)) for i in range(k+1))
            hist[pattern]+=1
        assert len(hist)==b and set(hist.values()) == {b*len(ordered)}
    print(f"B={b}: cap sites={len(points)}, correction blocks={len(choices)}, "
          f"designated original rows={len(ordered)}, exact new rows={len(captured)}, "
          f"per word per offset={b*len(ordered)}, full pair replay={full}")


if __name__ == "__main__":
    run(0,{0,1,4},True)
    run(1,{0,1,4},True)
    run(2,{0,4,6,7,9,13,15,27},False)
