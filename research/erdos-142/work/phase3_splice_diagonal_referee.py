"""Independent diagonal bound for arbitrary subsets of two-window splices.

Lengths are counted in units of 1/72. The untrimmed polygons have diagonal
breakpoints on the 1/24 grid. At the interior thirds of these intervals all
section intersections have integer endpoints in our units.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from pathlib import Path


def lengths(i,j,t):
    """Intersection of one physical square with T(0) on the diagonal t."""
    total = 0
    for s in (t,t+72):
        lo,hi = max(6*i,s-6*(j+1)),min(6*(i+1),s-6*j)
        if 48 < s < 84:
            total += max(0, hi-max(lo,36))
        if 84 < s < 102:
            total += max(0, hi-max(lo,36,s-36))
            total += max(0, min(hi,36,s-36)-max(lo,108-s))
    return total


TS = tuple(3*k+d for k in range(24) for d in (1,2))
PROFILES = {(i,j): {t:lengths(i,j,t) for t in TS}
            for i,j in product(range(12),repeat=2)}


@lru_cache(None)
def contribution(w,shift):
    i,j = divmod(w,6)
    x,y = shift
    return tuple(sum(PROFILES[(i+a-x)%12,(j+b-y)%12][(t-6*(x+y))%72]
                 for a,b in product((0,6),repeat=2)) for t in TS)


BASE = tuple(map(sum, zip(*(contribution(w,(0,0)) for w in range(36)))))


def assess(windows,shifts):
    profile = list(BASE)
    for w,g in zip(windows,shifts,strict=True):
        old = contribution(w,(0,0))
        new = contribution(w,tuple(g))
        profile = [v+a-b for v,a,b in zip(profile,new,old)]
    gross = excess = Q(0)
    for a,b in zip(profile[::2],profile[1::2]):
        left,right = sorted((2*a-b,2*b-a))
        assert 0 <= left <= right <= 72
        gross += Q(left+right,2*24*72)
        lo,hi = left-36,right-36
        if lo >= 0:
            excess += Q(lo+hi,2*24*72)
        elif hi > 0:
            excess += Q(hi*hi,2*(hi-lo)*24*72)
    return gross,gross-excess


def run(source, outfile):
    data = json.loads(source.read_text())
    rows = data.get("survivors",data.get("winners"))
    result = []
    target = Q(7,24)
    for r in rows:
        windows = r.get("win",r.get("windows"))
        shifts = r["shifts"] if "shifts" in r else [r["shift"]]*len(windows)
        gross,upper = assess(windows,shifts)
        result.append(dict(windows=windows, shifts=shifts, mass=r.get("multiplicity",1),
                           gross=str(gross), upper=str(upper)))
    if outfile:
        outfile.write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("Candidates",len(result),"represented",sum(r["mass"] for r in result))
    print("Upper excesses",Counter(str(Q(r["upper"])-target) for r in result))
    print("Represented beyond cutoff",sum(r["mass"] for r in result if Q(r["upper"])>target))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    assert assess([],[]) == (Q(7,24),Q(7,24))
    run(args.source,args.out)
