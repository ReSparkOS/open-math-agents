"""Reconstruct feasible wide-band lower bounds from three adjacent edge layers.

The only choices optimized here are additions on the three specified layers.
Every old point is retained and all other vacant sites stay vacant.
"""
from fractions import Fraction as F
from itertools import product

from phase3_orbit_local import Section
from phase3_orbit_referee import sample
from phase3_orbit_splice_referee import feasible


def make(q):
    u,v=F(1,7),F(2,11)
    S=sample(q,F(1,10000),u,v)
    def band(p,lo,hi):
        return lo<=((p[0]+p[1]+u+v)/q)%1<hi
    narrow=lambda p:band(p,F(5,8),F(19,24))
    wide=lambda p:band(p,F(1,3),F(5,6))
    layers=[[],[],[]]
    for p in product(range(q),repeat=2):
        if p in S or not narrow(p):continue
        x,y=p
        if x+y==2*q//3-1 and x>=q//2:layers[0].append(p)
        if y==q-1:layers[1].append(p)
        if x==q//2-1:layers[2].append(p)
    extra=sum(layers,[])
    assert len(extra)==len(set(extra)) and all(wide(p) for p in extra)
    return S,extra,layers,sum(map(narrow,S)),sum(map(wide,S))


def optimize(q):
    S,extra,layers,n0,w0=make(q)
    g=Section(q)
    enc=lambda points:sum(1<<(q*x+y) for x,y in points)
    base=enc(S)
    neg=g.negative(base)
    # Test additions individually. In these three cases every individually
    # feasible site can also be added simultaneously, proving a unique maximum.
    winner=frozenset((x,y) for x,y in extra if not g.core(
        base|enc([(x,y)]),neg|enc([((-x)%q,(-y)%q)])))
    assert feasible(q,S|winner)
    assert all(not feasible(q,S|{p}) for p in set(extra)-winner)
    print('q',q,'total, narrow and wide baseline',len(S),n0,w0,'available',
          list(map(len,layers)),'maximum layer additions',len(winner),
          'wide-band feasible size',w0+len(winner),'total',len(S)+len(winner),
          'omit',sorted(set(extra)-winner),flush=True)
    if q==48:
        # The public board log gives these edge counts, without coordinates.
        reported=[1,6,7]
        if all(len(set(layer)&winner)>=k for layer,k in zip(layers,reported)):
            match=frozenset(p for layer,k in zip(layers,reported)
                            for p in sorted(set(layer)&winner)[:k])
            assert len(match)==14 and feasible(q,S|match)
            print('independent +14 witness with reported layer counts',sorted(match))
    return len(winner)


if __name__=='__main__':
    for mesh in (24,36,48):optimize(mesh)
