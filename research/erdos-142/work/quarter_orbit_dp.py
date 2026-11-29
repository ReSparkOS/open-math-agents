"""Optimize all hole and lift patterns on a quarter-period orbit (Z/4)^d.

On each base fibre endpoints have the same base p. Two distinct lift tags v,w
force the middle base p xor v xor w to have smaller height if it is occupied.
Enumerating base orders is sufficient; the DP has one state per prefix set.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def bits(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask-=b


def translated(mask,p):
    return sum(1<<(i^p) for i in bits(mask))


def solve(d):
    n=2**d
    if n>16:
        raise ValueError("prefix enumeration supports dimensions 1 to 4")
    size=1<<n
    # Masks may be translated in the tag group to include zero.
    bestmask=[1]*size
    for tags in range(1,size,2):
        diff=0
        for a,b in combinations(bits(tags),2):
            diff |= 1<<(a^b)
        if bestmask[diff].bit_count()<tags.bit_count():
            bestmask[diff]=tags
    for b in range(1,n):
        step=1<<b
        for base in range(0,size,2*step):
            for v in range(base,base+step):
                if bestmask[v].bit_count()>bestmask[v+step].bit_count():
                    bestmask[v+step]=bestmask[v]
    score=[0]*size
    predecessor=[-1]*size
    for used in range(1,size):
        for p in bits(used):
            prev=used^(1<<p)
            tags=bestmask[translated(prev,p)]
            proposed=score[prev]+tags.bit_count()
            if proposed>score[used]:
                score[used]=proposed
                predecessor[used]=p
    masks=[0]*n
    order=[]
    used=size-1
    while used:
        p=predecessor[used]
        used ^= 1<<p
        masks[p]=bestmask[translated(used,p)]
        order.append(p)
    order.reverse()
    heights=[order.index(p) for p in range(n)]
    hist={k:sum(m.bit_count()==k for m in masks) for k in sorted({m.bit_count() for m in masks})}
    return dict(dimension=d,side=4,optimum=score[-1],tag_masks=masks,base_heights=heights,
                occupancy_histogram=hist,dp_states=size,score=score)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    with args.output.open("w",encoding="utf-8",newline="\n") as out:
        for d in range(1,5):
            obj=solve(d)
            print(json.dumps(obj,separators=(",",":")),file=out)
            print(d,obj["optimum"],obj["occupancy_histogram"],flush=True)
