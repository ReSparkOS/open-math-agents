"""Pack disjoint old-site certificates for the low-low cells in message 0055."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import random

from phase3_orbit_local import Section,chambers,template

CELLS=((7,11),(8,11),(9,10))


def members(bits):
    while bits:
        bit=bits&-bits
        yield bit.bit_length()-1
        bits^=bit


def residual(group,mask):
    neg=group.negative(mask)
    active=[i for i,f in enumerate(group.fs) if f&mask]
    while active:
        kept=[i for i in active if group.forbidden(mask,neg,i)]
        if len(kept)==len(active):
            return mask
        for i in set(active)-set(kept):
            mask &= ~group.fs[i]
            neg &= ~group.nfs[i]
        active=kept
    return 0


def small_core(group,mask,index,rng):
    core=residual(group,mask)
    if not core:
        return 0
    order=[k for k in members(core) if k!=index]
    rng.shuffle(order)
    size=len(order)//2
    while size:
        for j in range(0,len(order),size):
            bits=sum(1<<k for k in order[j:j+size])
            if core&bits:
                small=residual(group,core&~bits)
                if small:
                    core=small
        order=[k for k in order if (core>>k)&1]
        size=min(size//2,len(order))
    assert core>>index&1
    return core


def generate(q,cells,trials):
    assert q%24==0
    rng=random.Random(50055)
    divisors=[d for d in range(4,q+1,2) if q%d==0]
    groups={d:Section(d) for d in divisors}
    coords=list(product(range(q),repeat=2))
    sites=[p for p in coords if (24*p[0]//q,24*p[1]//q) in cells]
    maps={(p,d):[((p[0]+i*q//d)%q)*q+(p[1]+j*q//d)%q
                  for i,j in product(range(d),repeat=2)] for p in sites for d in divisors}
    records=[]
    for weight,(u,v) in chambers(q,F(0)):
        old={q*i+j for i,j in coords if template((i+u)/q,(j+v)/q,F(0))}
        assert not (old&{q*i+j for i,j in sites})
        def find_core(p,available):
            for d in divisors:
                indices=maps[p,d]
                mask=1|sum(1<<k for k,h in enumerate(indices) if h in available)
                core=small_core(groups[d],mask,0,rng)
                if core:
                    return {indices[k] for k in members(core)}
            return set()
        feasible_single={p for p in sites if not find_core(p,old)}
        candidates=[p for p in sites if p not in feasible_single]
        best=[]
        for it in range(trials):
            order=candidates.copy()
            rng.shuffle(order)
            available=old.copy()
            cores=[]
            for p in order:
                core=find_core(p,available)
                if not core:
                    continue
                available-=core
                cores.append(dict(extra=p,sites=[divmod(k,q) for k in sorted(core)]))
            if len(cores)>len(best):
                best=cores
            if len(best)==len(candidates):
                break
        records.append(dict(phase=[str(u),str(v)],weight=str(weight),cores=best))
        print("phase",u,v,"trial",it+1,"covered",len(best),"of",len(sites),
              "feasible singleton count",len(feasible_single),flush=True)
    return dict(q=q,cells=cells,chambers=records)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("--q",type=int,default=48)
    parser.add_argument("--trials",type=int,default=10)
    args=parser.parse_args()
    data=generate(args.q,CELLS,args.trials)
    assert len(data["chambers"])==4
    args.out.write_text(json.dumps(data,separators=(",",":"))+"\n")
