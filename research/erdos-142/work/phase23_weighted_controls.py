"""Matched controls for the fixed 565-site window; deterministic 256-test pilot."""
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random
from phase23_weighted_overlaps import P,bitmask,rotate,window

parent=rotate(window([(63,1450),(159,1450)]),8)
v=window([(63,1204),(159,1204),(1362,1204)])
domain=[x for x in range(P) if (parent>>x)&1]
children=[rotate(v,x) for x in range(P) if rotate(v,x)&~parent==0]
assert len(domain)==1693 and len(children)==55 and v.bit_count()==565

def greedy(order):
    have=[]
    banned=set()
    inv2=(P+1)//2
    for x in order:
        if x in banned:
            continue
        for y in have:
            banned.update(((2*x-y)%P,(2*y-x)%P,((x+y)*inv2)%P))
        have.append(x)
        if len(have)==71:
            return have
    raise ValueError("cannot complete cap at stated occupancy")

def first_order(counts):
    if max(counts)<36:
        return None
    return next(k for k in range(max(counts)+1) if
                sum((a-35)*comb(a,k) for a in counts)>0)

if __name__=="__main__":
    for kind in ("uniform","greedy cap"):
        maxima=[]
        orders=Counter()
        for seed in range(256):
            order=domain.copy()
            Random(seed).shuffle(order)
            selected=order[:71] if kind=="uniform" else greedy(order)
            S=set(selected)
            if kind=="greedy cap":
                assert all((2*x-y)%P not in S for x in S for y in S if x!=y)
            cap=bitmask(S)
            counts=[(cap&c).bit_count() for c in children]
            maxima.append(max(counts))
            orders[first_order(counts)]+=1
        print(kind, "passes",256-orders[None],"of 256; mean max",Fraction(sum(maxima),256),
              "range",(min(maxima),max(maxima)),"order histogram",dict(orders))
