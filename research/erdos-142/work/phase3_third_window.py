"""Try a third change on survivors of both earlier finite tests.

The first screen uses the continuum upper bound for the untrimmed footprint.
At the fixed trimming parameter, each later test uses every open phase of the
specified grid. Count translation choices of the third window once per seed
representative. A surviving setting would still require a continuum height.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from phase3_orbit_splice import alternatives
from phase3_splice_diagonal_referee import BASE, contribution


@lru_cache(None)
def budget(profile):
    twice_area_units = 0
    crossing = Q(0)
    for a,b in zip(profile[::2],profile[1::2]):
        lo,hi = sorted((2*a-b,2*b-a))
        if hi <= 36:
            twice_area_units += lo+hi
        elif lo >= 36:
            twice_area_units += 72
        else:
            twice_area_units += 72
            crossing += Q((36-lo)**2,hi-lo)
    return (twice_area_units-crossing)/(2*72*24)


def run(source,out,all_seeds):
    rows = json.loads(source.read_text())["survivors"]
    leader = max(rows,key=lambda row:Q(row["area"]))
    seeds = rows if all_seeds else [leader]
    eps = Q(1,10000)
    shifts = [p for p in product(range(12),repeat=2) if p != (0,0)]
    tests = {}
    for q in [12,24,36]:
        group,build = alternatives(q,eps)
        tests[q] = {g:build(*g) for g in shifts},lru_cache(maxsize=150000)(group.core)
    delta = {(w,g):tuple(x-y for x,y in zip(contribution(w,g),contribution(w,(0,0))))
             for w,g in product(range(36),shifts)}
    counts = Counter()
    winners = []
    for seed in seeds:
        i,j = seed["win"]
        f,h = map(tuple,seed["shifts"])
        prof = tuple(x+y+z for x,y,z in zip(BASE,delta[i,f],delta[j,h]))
        assert budget(prof) == Q(7,24)
        masks = {}
        for q,(stages,_) in tests.items():
            masks[q] = [(s^cf[i]^ch[j],n^nf[i]^nh[j])
                         for (_,s,n,cf,nf),(_,_,_,ch,nh) in zip(stages[f],stages[h])]
        for w,g in delta:
            if w in (i,j):
                continue
            counts["tested"] += 1
            profile = tuple(x+y for x,y in zip(prof,delta[w,g]))
            if budget(profile) <= Q(7,24):
                continue
            counts["continuum_upper_above"] += 1
            for q,(stages,core) in tests.items():
                changed = stages[g]
                if any(core(s^c[w],n^rev[w])
                       for (s,n),(_,_,_,c,rev) in zip(masks[q],changed)):
                    break
                counts[str(q)] += 1
            else:
                actual = sum(wt*(s^c[w]).bit_count() for (s,_),(wt,_,_,c,_) in
                             zip(masks[12],tests[12][0][g]))/144
                winners.append(dict(windows=[i,j,w],shifts=[f,h,g],area=str(actual)))
    result = dict(seeds=len(seeds),epsilon=str(eps),counts=counts,winners=winners)
    out.write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("Seeds",len(seeds),"counts",dict(counts),"survivors",len(winners))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--all",action="store_true")
    args = parser.parse_args()
    run(args.seeds,args.output,args.all)
