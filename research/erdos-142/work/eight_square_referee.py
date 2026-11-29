"""Independent upper-bound referee for 28 points, using direct mod-eight reflections.

The local feasibility check tries every order of the four doubling fibres
inside a parity coset. The global bound tries every occupied-fibre prefix up
to length nine. It accounts separately for supports ending at a shorter prefix.
Run with Python 3 and NumPy, with assertions enabled.
"""
from itertools import permutations, product
import numpy as np

Q=8
centres=list(product(range(4),repeat=2))
cutoff=9
target=28
sizes=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)


class Section:
    def __init__(self,px,py):
        self.points=[(x,y) for y in range(Q) for x in range(Q) if x%2==px and y%2==py]
        self.fibres=[]
        self.has_pair=[]
        masks=np.arange(65536,dtype=np.int32)
        for a,b in centres:
            self.fibres.append(sum(1<<i for i,(x,y) in enumerate(self.points)
                                   if (x%4,y%4)==(a,b)))
            conflicts=np.zeros(len(masks),dtype=bool)
            for i,(x,y) in enumerate(self.points):
                other=((2*a-x)%8,(2*b-y)%8)
                if other==(x,y): continue
                pair=(1<<i)|(1<<self.points.index(other))
                conflicts |= (masks&pair)==pair
            self.has_pair.append(conflicts)
        self.acceptable=np.zeros(len(masks),dtype=bool)
        for order in permutations(i for i,f in enumerate(self.fibres) if f):
            active=65535
            valid=np.ones(len(masks),dtype=bool)
            for c in order:
                valid &= ((masks & self.fibres[c])==0) | ~self.has_pair[c][masks&active]
                active &= ~self.fibres[c]
            self.acceptable |= valid
        self.acceptable &= ~self.has_pair[0]
        if (0,0) in self.points: self.acceptable &= (masks & 1)!=0
        self.initial=masks[self.acceptable]


def main():
    groups=[Section(a,b) for a,b in product(range(2),repeat=2)]
    caps=[int(sizes[g.initial].max()) for g in groups]
    assert caps==[9,7,7,7]
    options=[g.initial[sizes[g.initial]+(sum(caps)-cap)>=target] for g,cap in zip(groups,caps)]
    live=[65535 & ~g.fibres[0] for g in groups]
    visits=[0]*(cutoff+1)
    def dfs(remaining,options,live):
        depth=16-len(remaining)
        visits[depth]+=1
        assert depth<cutoff, "A prefix survives the chosen cutoff"
        if 4*depth>=target:
            ended=[o[(o&mask)==0] for o,mask in zip(options,live)]
            assert any(len(e)==0 for e in ended) or sum(int(sizes[e].max()) for e in ended)<target
        for c in remaining:
            child=[]
            for g,o,mask in zip(groups,options,live):
                allowed=~g.has_pair[c][o&mask]
                if g.fibres[c]: allowed &= (o & g.fibres[c])!=0
                child.append(o[allowed])
            if any(len(o)==0 for o in child): continue
            if sum(int(sizes[o].max()) for o in child)<target: continue
            dfs(remaining-{c},child,[m & ~g.fibres[c] for m,g in zip(live,groups)])
    dfs(set(range(1,16)),options,live)
    print("PASS. No admissible size-28 support. Local caps:",caps,
          "surviving prefixes by length:",visits[1:])


if __name__=="__main__":
    main()
