"""Exact checks for the 10-row table, its powers, and one-role deletions (Python 3)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


P = ((0,1,4,5),(0,1,3,4),(1,4,5,8))
OTHER = (((0,3,4,7),(0,1,3,4),(3,4,7,8)),
         ((0,3,5,8),(0,2,5,7),(5,7,8,10)))


def row_set(parts):
    X,Y,Z = parts
    return {(x,y,x+y) for x,y in product(X,Y) if x+y in Z}


def maps(parts):
    X,Y,Z = parts
    pools = list(map(set,parts))
    for u,v,w,s in product(X,X,X,Y):
        a,b = v-u,w-u
        images = ((u,v,w,u+a+b), (s,s+a,s+b-a,s+b),
                  (u+s+a,u+s+b,u+s+a+b,u+s+2*b))
        if all(all(x in pool for x in block) for pool,block in zip(pools,images)):
            yield images


def table_tests():
    source_rows = row_set(P)
    for X,Y,Z in (P,)+OTHER:
        for target in [(X,Y,Z),(Y,X,Z)]:
            rank_types = Counter()
            target_rows = row_set(target)
            for images in maps(target):
                role_maps = [dict(zip(x,y)) for x,y in zip(P,images)]
                assert all(tuple(f[t] for f,t in zip(role_maps,edge)) in target_rows
                           for edge in source_rows)
                rank_types[tuple(len(set(x)) for x in images)] += 1
            assert rank_types == {(1,1,1):10,(4,4,4):2}
    inverse = tuple(tuple(reversed(s)) for s in P)
    assert inverse in list(maps(P))
    print("six sorted tables: each has 10 constant and 2 injective maps from P")
    X2 = tuple(tuple(32*x+y for x,y in product(part,repeat=2)) for part in P)
    rank_types = Counter(tuple(len(set(x)) for x in h) for h in maps(X2))
    assert rank_types == {(1,1,1):100,(4,4,4):44}
    assert len(row_set(X2)) == 100
    print("k=2 direct integer enumeration: 100 genuine rows, 44 labeled embeddings, 22 copies")


def exact_restrictions(k,check_all=False):
    E = sorted(row_set(P))
    rev = [dict(zip(role,reversed(role))) for role in P]
    inv = [E.index(tuple(f[value] for f,value in zip(rev,row))) for row in E]
    assert all(inv[inv[i]]==i and inv[i]!=i for i in range(10))
    orbit = [min(i,inv[i]) for i in range(10)]
    orbit_value = [sorted(set(orbit)).index(s) for s in orbit]
    lines = set()
    for pattern in product(range(12),repeat=k):
        if max(pattern)<10:
            continue
        line = frozenset(tuple(d if d<10 else (i if d==10 else inv[i]) for d in pattern)
                         for i in range(10))
        vals = sorted({sum(orbit_value[i] for i in w) for w in line})
        step = sum(d>=10 for d in pattern)
        assert vals == [vals[0]+j*step for j in range(5)]
        lines.add(line)
    assert len(lines) == (12**k-10**k)//2
    outer = {0,5}
    def bitmask(word):
        return sum(1 << j for j,i in enumerate(word) if E[i][0] in outer)
    orbit_lines = {tuple(sorted({bitmask(w) for w in line})) for line in lines}
    expected = {(a,b) for a,b in combinations(range(1<<k),2) if a&b==a}
    assert orbit_lines == expected
    numer = [comb(k,j)*2**j*3**(k-j) for j in range(k+1)]
    if check_all:
        best = 0
        for subset in range(1<<(1<<k)):
            if any(subset>>a&1 and subset>>b&1 for a,b in expected):
                continue
            value = sum(2**s.bit_count()*3**(k-s.bit_count())
                        for s in range(1<<k) if subset>>s&1)
            best=max(best,value)
        assert best == max(numer)
    print(f"k={k} copies={len(lines)} optimal orbit-symmetric induced retention="
          f"{Fraction(max(numer),5**k)}")


def check_rounding():
    additions = midpoints = 0
    for b in (2,3):
        q = 4*b-3
        input_phases = [(10*i+e,i) for i in range(b) for e in range(-2,3)]
        output_phases = [(10*i+e,i) for i in range(2*b-1) for e in range(-2,3)]
        for (x,i),(y,j),(z,l) in product(input_phases,input_phases,output_phases):
            if (x+y-z)%(10*q)==0:
                assert i+j==l
                additions += 1
        for (x,i),(y,j),(z,l) in product(output_phases,repeat=3):
            if (x+z-2*y)%(10*q)==0:
                assert i+l==2*j
                midpoints += 1
    print(f"exact rounding checks at two alphabet sizes: {additions} additions, "
          f"{midpoints} midpoint equations")


if __name__=="__main__":
    table_tests()
    for k in range(1,5):
        exact_restrictions(k,check_all=k<=3)
    check_rounding()
