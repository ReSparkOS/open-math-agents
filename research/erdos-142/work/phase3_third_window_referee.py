"""Independent third-window replay. Python standard library, no arguments.

Count the diagonal sections from individual intervals in 1/72 units and
integrate their capped linear interpolants in exact integer arithmetic.
Check grid obstructions with ordinary coordinate sets and endpoint incidence.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import lcm
from pathlib import Path

from phase3_orbit_splice_referee import feasible, variations


SHIFTS = [g for g in product(range(12), repeat=2) if g != (0, 0)]
DIAGONALS = [j for j in range(72) if j % 3]
SCALE = lcm(*range(1, 73))


def tile(x, y):
    # Coordinates are in 1/144 units, at midpoints of 1/72 intervals.
    s = x + y
    return ((x >= 72 and 96 < s <= 168)
            or (x >= 72 and y < 72 and 168 < s <= 204)
            or (x < 72 <= y and 168 < s <= 204 and 2*x+y > 216))


def diagonal_changes():
    # On these slices every tile edge, window edge, or translated tile edge
    # intersects at an even coordinate, so a midpoint counts its whole interval.
    samples = []
    base = []
    for t in DIAGONALS:
        pts = []
        for x in range(1, 144, 2):
            y = (2*t-x) % 144
            w = ((x//12) % 6)*6 + (y//12) % 6
            pts.append((w, x, y, int(tile(x, y))))
        samples.append(pts)
        base.append(sum(original for _, _, _, original in pts))
    changes = {}
    for a,b in SHIFTS:
        arrays = [[0]*48 for _ in range(36)]
        for h,points in enumerate(samples):
            for w,x,y,original in points:
                arrays[w][h] += int(tile((x-12*a)%144,(y-12*b)%144))-original
        for w,array in enumerate(arrays):
            changes[w,(a,b)] = tuple(array)
    return tuple(base),changes


@lru_cache(None)
def capped_segment(a,b):
    left,right = sorted((2*a-b,2*b-a))
    assert 0 <= left <= right <= 72
    if left >= 36:
        return 72*SCALE
    plain = (left+right)*SCALE
    if right <= 36:
        return plain
    return plain-(right-36)**2*(SCALE//(right-left))


@lru_cache(maxsize=150000)
def capped(profile):
    # Return the capped polygon area multiplied by 2*24*72*SCALE.
    return sum(capped_segment(a,b) for a,b in zip(profile[::2],profile[1::2]))


def main():
    seeds = json.loads(Path(__file__).with_name('phase3_orbit_twoshift24.json')
                       .read_text())['survivors']
    leader = max(seeds, key=lambda r:Fraction(r['area']))
    base, delta = diagonal_changes()
    target = (7*(2*24*72)//24)*SCALE
    assert capped(base)==target
    grids = {}
    for q in (12,24):
        move,weights = variations(q,Fraction(1,10000))
        # Compare ordinary coordinate differences across distinct phase masks.
        changes = {}
        for shift in SHIFTS:
            rows = move(*shift)
            for w in range(36):
                changes[w,shift] = tuple(f[w] for _,_,f in rows)
        grids[q] = tuple(weights),changes
    choices = []
    for w in range(36):
        local = Counter((delta[w,g],grids[12][1][w,g],grids[24][1][w,g]) for g in SHIFTS)
        choices.append(local)
    total = Counter()
    best = None
    for seed in seeds:
        (i,j),(f,h) = seed['win'],map(tuple,seed['shifts'])
        profile = tuple(a+b+c for a,b,c in zip(base,delta[i,f],delta[j,h]))
        assert capped(profile)==target
        states = {}
        for q,(initial,flips) in grids.items():
            states[q] = tuple(A^B^C for A,B,C in zip(initial,flips[i,f],flips[j,h]))
        hist = Counter()
        for w,variants in enumerate(choices):
            if w in (i,j):
                continue
            for (d,f12,f24),mult in variants.items():
                hist['total'] += mult
                if capped(tuple(a+b for a,b in zip(profile,d))) <= target:
                    continue
                hist['screen'] += mult
                for q,changed in ((12,f12),(24,f24)):
                    if any(not feasible(q,S^C) for S,C in zip(states[q],changed)):
                        break
                    hist[q] += mult
        total.update(hist)
        if seed==leader:
            best=hist
    fields=('total','screen',12,24)
    assert tuple(best[k] for k in fields)==(4862,1368,37,0)
    assert tuple(total[k] for k in fields)==(1220362,244228,14541,0)
    print('PASS',len(seeds),'seeds',dict(total),'leader',dict(best))


if __name__=='__main__':
    main()
