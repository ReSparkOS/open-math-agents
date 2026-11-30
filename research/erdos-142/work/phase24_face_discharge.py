"""Verify the local 3-dimensional discharging inequality, using only Python's standard library.

    python work/phase24_face_discharge.py

Coordinates from the radius-three abstract integer lattice suffice. Indicators
that can affect none of the degree or face counts are set to zero.
"""
from collections import Counter
from itertools import combinations, product

ORIGIN = (0, 0, 0)
AXES = ((1,0,0), (0,1,0), (0,0,1))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
DIRECTIONS = AXES + tuple(map(neg, AXES))
TYPES = [(d, s) for d in range(4) for s in range(d*(d-1)//2+1)]
POTENTIAL = dict(zip(TYPES, (0, 0, 0, -9, -6, -12, -15, -17)))
ROOT_CUBES = [
    frozenset(tuple(sign*bit for sign,bit in zip(signs,bits))
              for bits in product((0,1), repeat=3))
    for signs in product((-1,1),repeat=3)
]

def legal(occupied):
    for x,z in combinations(occupied,2):
        twice=add(x,z)
        if not any(c%2 for c in twice) and tuple(c//2 for c in twice) in occupied:
            return False
    return not any(cube <= occupied for cube in ROOT_CUBES)

def legal_extensions(occupied, optional):
    choices=sorted(optional)
    def visit(i,current):
        if i==len(choices):
            yield current
            return
        yield from visit(i+1,current)
        extended=current | {choices[i]}
        if legal(extended):
            yield from visit(i+1,extended)
    yield from visit(0, occupied)

def links(point, occupied):
    return [d for d in DIRECTIONS if add(point,d) in occupied]

def corners(point, directions):
    return {add(add(point,e),f) for e,f in combinations(directions,2) if e != neg(f)}

def vertex_type(point, occupied):
    directions=links(point,occupied)
    return len(directions), len(corners(point,directions) & occupied)

def check():
    assert all(sum(a*b for a,b in zip(v,(1,5,25)))!=0
               for v in product(range(-3,4),repeat=3) if 0<sum(map(abs,v))<=3)
    by_degree=Counter()
    by_pattern=set()
    worst=1000
    for d in range(4):
        neighbors=AXES[:d]
        first={ORIGIN,*neighbors}
        fixed={ORIGIN,*DIRECTIONS}
        second={add(y,v) for y in neighbors for v in DIRECTIONS}-fixed
        for near in legal_extensions(first,second):
            # Each candidate at distance three closes a face of a root neighbor
            # whose first two edges have already been observed at distance two.
            third=set()
            for y in neighbors:
                third |= corners(y,links(y,near))
            third-=fixed|second
            for occupied in legal_extensions(near,third):
                t=vertex_type(ORIGIN,occupied)
                neighbor_types=tuple(sorted(vertex_type(y,occupied) for y in neighbors))
                assert t[0]==d
                lhs=18*(3-d)-d*POTENTIAL[t]+sum(POTENTIAL[u] for u in neighbor_types)
                assert lhs>=6, (occupied,t,neighbor_types,lhs)
                by_pattern.add((t,neighbor_types))
                by_degree[d]+=1
                worst=min(worst,lhs)
    hist=[sum(t[0]==d for t,_ in by_pattern) for d in range(4)]
    assert hist==[1,4,13,24] and worst==6
    print("Completions by root degree:",*[by_degree[i] for i in range(4)])
    print("Distinct (root type, multiset of neighbor types):",hist,"total",sum(hist))
    print("Smallest integer local balance:",worst)
    print("Every tested midpoint step of lattice length at most 3 has nonzero (1,5,25) image.")
    return sorted(by_pattern)

if __name__=="__main__": check()
