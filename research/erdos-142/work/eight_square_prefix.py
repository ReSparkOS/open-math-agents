"""Exact upper bounds on the height-admissible size in (Z/8)^2.

Translate a highest point to zero. In each parity coset enumerate the 16-bit
local subsets that could occur. Branch on the next occupied doubling fibre
in descending height order. Endpoints reflecting through that fibre belong to
the same parity coset and cannot both survive to that step. Candidate sets
from different cosets can therefore be filtered separately. An unfinished
prefix is counted as a possible solution, so a zero count is a valid bound.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product

PARITIES = list(product(range(2), repeat=2))
BASES = list(product(range(4), repeat=2))


def prepare(parity):
    pts = [(2*x+parity[0],2*y+parity[1]) for x,y in BASES]
    fibres = [BASES.index((x%4,y%4)) for x,y in pts]
    own = sorted(set(fibres))
    fibre_masks = {c:sum(1<<i for i,f in enumerate(fibres) if f==c) for c in own}
    rows = [[] for _ in BASES]
    for i,j in combinations(range(16),2):
        x,y=pts[i]; z,w=pts[j]
        centre=((x+z)//2%4,(y+w)//2%4)
        rows[BASES.index(centre)].append((i,j))
    ok=bytearray(1<<16); ok[0]=1
    masks=[]
    pair_masks=[[(1<<i)|(1<<j) for i,j in row] for row in rows]
    for m in range(1,1<<16):
        if any(m&a==a for a in pair_masks[0]): continue
        for c in own:
            if m&fibre_masks[c] and not any(m&a==a for a in pair_masks[c]):
                ok[m]=ok[m & ~fibre_masks[c]]
                break
        if ok[m] and (parity!=(0,0) or m&1): masks.append(m)
    return masks,rows,fibres


class Candidates:
    def __init__(self, prep, minimum):
        masks,rows,fibres=prep
        self.masks=[m for m in masks if m.bit_count()>=minimum]
        self.full=(1<<len(self.masks))-1
        # These sets are indexed by possible local masks, not by grid points.
        bits=[sum(1<<k for k,m in enumerate(self.masks) if m&(1<<i)) for i in range(16)]
        self.sizes=[sum(1<<k for k,m in enumerate(self.masks) if m.bit_count()==s)
                    for s in range(17)]
        self.occupied=[0]*16
        for i,c in enumerate(fibres): self.occupied[c] |= bits[i]
        self.rows=[[(1<<fibres[i] | 1<<fibres[j], bits[i]&bits[j]) for i,j in row]
                   for row in rows]

    def cap(self,options):
        return next(s for s in range(16,-1,-1) if options & self.sizes[s])

    def extend(self,options,old,c,require_occupied):
        if require_occupied: options &= self.occupied[c]
        for endpoints,bad in self.rows[c]:
            if not endpoints&old: options &= ~bad
        return options


def test(prepared,target,depth):
    caps=[max(m.bit_count() for m in data[0]) for data in prepared]
    groups=[Candidates(data,target-sum(caps)+cap) for data,cap in zip(prepared,caps)]
    owners=[PARITIES.index((x%2,y%2)) for x,y in BASES]
    visited=Counter()
    def search(old,choices):
        d=old.bit_count()
        visited[d]+=1
        if d>=depth: return True
        # Also cover the possibility that all occupied fibres have been used.
        if d*4>=target:
            stop=[]
            for g,options in zip(groups,choices):
                for i in range(16):
                    if not old>>i&1: options &= ~g.occupied[i]
                stop.append(options)
            if all(stop) and sum(g.cap(o) for g,o in zip(groups,stop))>=target: return True
        for c in range(1,16):
            if old>>c&1: continue
            remaining=[g.extend(o,old,c,k==owners[c]) for k,(g,o) in enumerate(zip(groups,choices))]
            if not all(remaining): continue
            if sum(g.cap(o) for g,o in zip(groups,remaining))<target: continue
            if search(old|1<<c,remaining): return True
        return False
    possible=search(1,[g.full for g in groups])
    return possible,dict(sorted(visited.items()))


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--depth",type=int,default=5,choices=range(1,17))
    parser.add_argument("--targets",type=int,nargs="+",default=[30,29,28])
    args=parser.parse_args()
    prepared=[prepare(p) for p in PARITIES]
    print("Local caps:",[max(m.bit_count() for m in r[0]) for r in prepared],flush=True)
    for t in args.targets:
        survives,counts=test(prepared,t,args.depth)
        print("size",t,"depth",args.depth,"surviving prefix",survives,"visited",counts,flush=True)
