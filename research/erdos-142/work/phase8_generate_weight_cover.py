"""Build rational, checkable deletion certificates for the twelve quarter cubes.

Run from this directory. The independent verifier only needs the emitted JSON.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import gcd, lcm
from pathlib import Path
import sys


CELL_LEVELS = {
    (0, 2): (2, 3), (0, 3): (0, 1), (1, 0): (0, 1),
    (1, 1): (0, 1), (2, 0): (2, 3), (2, 1): (0, 1),
}


@lru_cache(None)
def grid_rows(q):
    sites = [p for p in product(range(q), repeat=3)
             if 4*p[2]//q in CELL_LEVELS.get((4*p[0]//q, 4*p[1]//q), ())]
    ids = {p: i for i, p in enumerate(sites)}
    fields = [(sum(p), p[0]+p[1], p[0] % (q//2)) for p in sites]
    rows = []
    for j, y in enumerate(sites):
        for i, x in enumerate(sites):
            z = tuple((2*v-u) % q for u, v in zip(x,y))
            k = ids.get(z, -1)
            if k <= i:
                continue
            triples = tuple(zip(fields[i], fields[j], fields[k]))
            constant = tuple(a*a + c*c - 2*b*b for a,b,c in triples)
            slope = tuple(2*(a+c-2*b) for a,b,c in triples)
            rows.append(((i,j,k), constant, slope))
    return rows


def ray(r, s):
    values = (r*s, 1-r, r*(1-s))
    den = lcm(*(v.denominator for v in values))
    ints = [int(den*x) for x in values]
    return tuple(x//gcd(*ints) for x in ints)


@lru_cache(None)
def forbidden(q, weights):
    a,t,b = weights
    out = set()
    for indices, value, slope in grid_rows(q):
        da, dt, db = a*slope[0], t*slope[1], b*slope[2]
        corner_max = (a*value[0]+t*value[1]+b*value[2] +
                      max(0,da+dt+db)+max(0,da+dt)+max(0,da))
        if corner_max <= 0:
            out.add(indices)
    return out


def disjoint_rows(rows, goal, middle_first=False):
    chosen = []
    while rows:
        deg = Counter(i for row in rows for i in row)
        def key(row):
            tie = (row[1],row[0],row[2]) if middle_first else row
            return sum(deg[i] for i in row), tie
        pick = min(rows, key=key)
        chosen.append(pick)
        if len(chosen) == goal:
            return chosen
        rows = {row for row in rows if set(pick).isdisjoint(row)}
    return []


def cover(rect, depth=0):
    r0,r1,s0,s1 = rect
    corners = {ray(r,s) for r,s in product((r0,r1),(s0,s1))}
    for q, goal in ((8,16),(12,54)):
        rows = set.intersection(*(forbidden(q,v) for v in corners))
        chosen = disjoint_rows(rows, goal)
        if chosen:
            return {'q':q,'rows':chosen}
    if depth >= 5:
        raise ValueError(f"No certificate at rectangle {rect}")
    rmid,smid = (r0+r1)/2,(s0+s1)/2
    return [cover((lo,hi,left,right), depth+1)
            for lo,hi in ((r0,rmid),(rmid,r1))
            for left,right in ((s0,smid),(smid,s1))]


if __name__ == '__main__':
    tree = cover((F(0),F(1),F(0),F(1)))
    dominant = []
    for middle_weight in ((1,1,0),(1,0,1)):
        rays = ((1,0,0),middle_weight,(1,1,1))
        rows = set.intersection(*(forbidden(8,v) for v in rays))
        chosen = disjoint_rows(rows,22,middle_first=True)
        assert len(chosen) == 22
        dominant.append(chosen)
    dest = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('phase8_weight_cover.json')
    certificate = {'cover': tree, 'dominant': dominant}
    dest.write_text(json.dumps(certificate,separators=(',',':'))+'\n',encoding='utf-8')
