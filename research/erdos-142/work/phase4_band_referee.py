"""Verify the finite optima for Claude's first three physical bands.

Independent of the witness search. All heights and modular triples are
checked using Python integers. Polygon integration uses exact rational cuts.
"""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

from torus_polygons import area,cut,source_regions


def sampled(i,j):
    a = (i+Q(1,7))/24
    b = (j+Q(2,11))/24
    s = a+b
    e = Q(1,10000)
    if a >= Q(1,2) and Q(2,3)<s<=Q(7,6):
        return True
    return (Q(7,6)+e<s<=Q(17,12) and
            ((a>=Q(1,2) and b<Q(1,2)) or
             (a<Q(1,2)<=b and 2*a+b>=Q(3,2)+e)))


def explicit_height(points):
    classes = {(i%12,j%12) for i,j in points}
    rows = {c:set() for c in classes}
    for x,z in product(points,repeat=2):
        if x >= z or any((x[k]+z[k])%2 for k in (0,1)):
            continue
        middle = tuple((x[k]+z[k])//2%12 for k in (0,1))
        if middle in rows:
            rows[middle].add(tuple((p[0]%12,p[1]%12) for p in (x,z)))
    remaining = set(classes)
    layers = []
    while remaining:
        removed = {c for c in remaining if all(a not in remaining or b not in remaining
                                                for a,b in rows[c])}
        assert removed, "No valid finite height"
        layers.append(removed)
        remaining -= removed
    h = {c:3**k for k,layer in enumerate(reversed(layers)) for c in layer}
    assert all(h[a]+h[b]>2*h[c] for c in classes for a,b in rows[c])
    return h


def finite(path):
    old = {p for p in product(range(24),repeat=2) if sampled(*p)}
    records = json.loads(path.read_text())
    assert [r["start"] for r in records] == [0,1,2]
    for r in records:
        k = r["start"]
        added = set(map(tuple,r["added"]))
        band = {p for p in product(range(24),repeat=2) if k<=(sum(p)%24)<k+4}
        assert added and added<=band-old and len(band&old)==r["baseline"]
        points = old|added
        height = explicit_height(points)
        counts = [sum(sum(p)%24==j for p in points) for j in range(k,k+4)]
        assert counts == [13]*4
        print("start",k,"baseline",r["baseline"],"attained",sum(counts),
              "maximum finite height in this certificate",max(height.values()))


def continuum():
    for e in [Q(1,10000),Q(1,240),Q(1,36),Q(1,24)]:
        regions = source_regions(eps=e)
        gross = sum(map(area,regions))
        expected_gross = Q(7,24)-Q(7,12)*e+Q(3,4)*e**2
        assert gross == expected_gross
        expected = [gross,Q(7,24)-e/24-e**2/4,Q(7,24)-e**2/4]
        for k in range(3):
            lo,hi=Q(k,24),Q(k+4,24)
            pieces = [cut(region,[(1,1,lo+d),(-1,-1,-hi-d)])
                      for region,d in product(regions,(0,1))]
            occupied = sum(area(piece) for piece in pieces if piece)
            assert gross-occupied+(hi-lo)/2 == expected[k]
        print("epsilon",e,"continuum area ceilings",*expected)


if __name__ == "__main__":
    finite(Path(sys.argv[1]))
    continuum()
