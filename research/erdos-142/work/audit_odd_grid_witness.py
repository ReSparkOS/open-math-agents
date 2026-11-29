"""Audit a finite odd-grid witness and its least possible integer height cap.

Read a JSON witness with 'moduli' and 'set' on stdin. Enumerate unordered
endpoints, recompute the midpoint, and derive a height without using the
supplied removal order. A midpoint core rules out a strict height.
"""
from itertools import combinations
import json
import sys


def audit(witness):
    moduli = witness["moduli"]
    assert all(m > 1 and m % 2 for m in moduli)
    points = [tuple(p) for p in witness["set"]]
    index = {p:i for i,p in enumerate(points)}
    assert points and len(index) == len(points)
    assert all(len(p) == len(moduli) and all(0 <= x < m for x,m in zip(p,moduli))
               for p in points)
    pairs = [[] for _ in points]
    triples = []
    inv2 = [pow(2,-1,m) for m in moduli]
    for a,b in combinations(range(len(points)),2):
        mid = tuple((x+z)*inv % m for x,z,inv,m in zip(points[a],points[b],inv2,moduli))
        if mid in index:
            y = index[mid]
            pairs[y].append((a,b))
            triples.append((a,y,b))
    remaining = set(range(len(points)))
    layers = []
    while remaining:
        drop = {y for y in remaining if all(a not in remaining or b not in remaining
                                             for a,b in pairs[y])}
        if not drop:
            return dict(size=len(points), core_size=len(remaining))
        layers.append(len(drop))
        remaining -= drop

    # Every feasible nonnegative reversed height dominates zero and each
    # update by induction. A fixed point attains its own maximum as a cap.
    g = [0]*len(points)
    while True:
        changed = False
        for a,y,b in triples:
            value = (g[a]+g[b]+2)//2
            if value > g[y]:
                g[y] = value
                changed = True
        if not changed:
            break
    cap = max(g)
    h = [cap-v for v in g]
    assert all(h[a]+h[b]-2*h[y] >= 1 for a,y,b in triples)
    return dict(moduli=moduli, size=len(points), triples=len(triples), peeling_layers=layers,
                minimum_cap=cap, heights_in_input_order=h)


if __name__ == "__main__":
    print(json.dumps(audit(json.load(sys.stdin)), indent=2))
