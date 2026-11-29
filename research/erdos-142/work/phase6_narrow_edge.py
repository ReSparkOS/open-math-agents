"""Exact no-deletion optimum in the physical band [5/8,19/24) at q=24,36,48.

Check the same constructive edge pattern at 72,96 as well. Optional positional
argument writes the q=48 points and ranks in Claude's band_job witness format.
The bitset search and the direct coordinate referee use separate representations.
"""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys
from phase3_orbit_local import Section, template
from phase3_patch_coupled import peel

U,V=F(1,7),F(2,11)


def run(q,warmstart=None):
    group=Section(q)
    old=set()
    band=set()
    layers=[set(),set(),set()]
    for i,j in product(range(q),repeat=2):
        x,y=(i+U)/q,(j+V)/q
        if template(x,y,F(1,10000)):
            old.add((i,j))
        if not F(5,8)<=(x+y)%1<F(19,24):
            continue
        band.add((i,j))
        if i+j==2*q//3-1 and i>=q//2:
            layers[0].add((i,j))
        if i==q//2-1 and y>=F(1,6):
            layers[1].add((i,j))
        if j==q-1 and x>=F(2,3):
            layers[2].add((i,j))
    add=set.union(*layers)
    assert sum(map(len,layers))==len(add) and add.isdisjoint(old)
    if q%24==0:
        r=q//24
        assert list(map(len,layers))==[4*r,3*r+1,3*r+1]
    encode=lambda s:sum(1<<(i*q+j) for i,j in s)
    base=encode(old)
    chosen=old|add
    bad,order=peel(group,encode(chosen))
    assert not bad
    n=q//2
    ranks={divmod(c,n):rank for rank,cells in enumerate(order) for c in cells}
    heights={p:3**(len(order)-1-ranks[p[0]%n,p[1]%n]) for p in chosen}
    # Enumerate the actual modular midpoint rows directly. Reflected identical
    # endpoints need nonstrict gain, and distinct endpoints need positive gain.
    for (i,j),h in heights.items():
        for (a,b),left in heights.items():
            z=((2*i-a)%q,(2*j-b)%q)
            if z in heights:
                gain=left+heights[z]-2*h
                assert gain>=0 and ((a,b)==z or gain>0)
    if q<=48:
        for i,j in sorted(band-old-add):
            candidate=base|(1<<(q*i+j))
            core,_=peel(group,candidate)
            assert core and (core&candidate)==core
            support={divmod(k,q) for k in range(core.bit_length()) if core>>k&1}
            for x,y in {(a%n,b%n) for a,b in support}:
                assert any((a,b)!=(z:=((2*x-a)%q,(2*y-b)%q)) and z in support
                           for a,b in support)
    if warmstart is not None:
        # Give inactive cousin classes any legal rank. They create no constraints.
        data=dict(n=n,q=q,phase=[str(U),str(V)],points=sorted(chosen),
                  ranks={str([i,j]):ranks.get((i,j),0) for i,j in product(range(n),repeat=2)})
        warmstart.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')
    print(q,'old',len(old),'band old',len(band&old),'available',len(band-old),
          'edge lengths',list(map(len,layers)),'total',len(chosen),'rank count',len(order),
          'exact no-deletion maximum' if q<=48 else 'verified lower bound',flush=True)


if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else None
    for q in (24,36,48,72,96):
        run(q,path if q==48 else None)
