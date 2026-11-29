"""Verify the extension optimum and export a feasible membership/rank warm start."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

import numpy as np
from phase3_patch_single import Section


def verify(path,warm):
    data=json.loads(path.read_bytes())
    q=data["q"]
    assert data["phase"]==["1/7","2/11"] and data["epsilon"]=="1/10000"
    assert q>0 and q%2==0
    n=q//2
    pts=list(product(range(q),repeat=2))
    def section(p):
        return ((sum(p)+Q(1,7)+Q(2,11))/q)%1
    def published(p):
        a,b=(p[0]+Q(1,7))/q,(p[1]+Q(2,11))/q
        s=a+b
        if a>Q(1,2) and Q(2,3)<s<Q(7,6):
            return True
        if Q(7,6)+Q(1,10000)<s<Q(17,12):
            return a>Q(1,2)>b or (a<Q(1,2)<b and 2*a+b>Q(3,2)+Q(1,10000))
        return False
    base={p for p in pts if published(p)}
    wide={p for p in pts if Q(1,3)<=section(p)<Q(5,6)}
    narrow={p for p in pts if Q(5,8)<=section(p)<Q(19,24)}
    assert len(base)==data["base"] and len(base&wide)==data["band_base"]
    model=Section(q)
    old=np.array([p in base for p in pts])
    singles=set()
    for i,j in sorted(wide-base):
        old[i*q+j]=True
        if model.feasible(old):
            singles.add((i,j))
        old[i*q+j]=False
    assert singles==set(map(tuple,data["eligible"]))==set(map(tuple,data["added"]))
    chosen=singles|base
    def fibre(p): return (p[0]%n,p[1]%n)
    rows={fibre(p):set() for p in chosen}
    for m in chosen:
        for x in chosen:
            z=((2*m[0]-x[0])%q,(2*m[1]-x[1])%q)
            if z in chosen and x<z:
                rows[fibre(m)].add((fibre(x),fibre(z)))
    remain=set(rows)
    ranks={}
    while remain:
        highest={c for c in remain if all(x not in remain or z not in remain for x,z in rows[c])}
        assert highest
        rank=len(set(ranks.values()))
        ranks.update((c,rank) for c in highest)
        remain-=highest
    h={c:3**(max(ranks.values())-v) for c,v in ranks.items()}
    assert all(h[a]+h[b]>2*h[c] for c in rows for a,b in rows[c])
    if warm:
        warm.write_text(json.dumps(dict(q=q,phase=data["phase"],points=sorted(chosen),
            rank_by_base=[[i,j,ranks.get((i,j),0)] for i,j in product(range(n),repeat=2)]),
            separators=(",",":"))+"\n")
    print(q,"baseline",len(base),"wide",len(base&wide),"->",len(chosen&wide),
          "narrow",len(base&narrow),"->",len(chosen&narrow),"total",len(chosen))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record",type=Path)
    parser.add_argument("--warm",type=Path)
    args=parser.parse_args()
    verify(args.record,args.warm)
