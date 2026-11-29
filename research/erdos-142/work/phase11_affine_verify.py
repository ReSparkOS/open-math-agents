"""Exact checks for the nine-point LP and compatible marginal repair.

Standard library only. The second test enumerates all affine maps, every
four-site test, and all its marginals through order three.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def subsets(mask):
    s=mask
    while s:
        yield s
        s=(s-1)&mask
    yield 0


def triples(xs):
    return [1<<i|1<<j|1<<k for i,j,k in combinations(range(len(xs)),3)
            if xs[i]+xs[k]==2*xs[j]]


def nine():
    forbidden=triples(range(9))
    catalog=json.loads(Path(__file__).with_name("phase11_affine_nine.json").read_text())
    neighbors=sum(1<<j for j in (0,2,3,5,6,8))
    legal=[s for s in range(1<<9) if all(s&t!=t for t in forbidden)]
    assert max((s&255).bit_count() for s in legal)==4
    assert max((s&neighbors).bit_count() for s in legal if s&16)==2
    for degree,target in ((1,Fraction(1,2)),(2,Fraction(1,3))):
        item=catalog[str(degree)]
        law={int(s,16):Fraction(v,item['denominator']) for s,v in item['weights']}
        assert sum(law.values())==1 and all(v>0 and s in legal for s,v in law.items())
        for j in range(1,degree+1):
            for ids in combinations(range(9),j):
                test=sum(1<<i for i in ids)
                assert sum(w for s,w in law.items() if s&test==test)==target**j
        print('nine sites, degree',degree,'density',target,'common denominator',item['denominator'])


def finite_repair():
    # The complete affine family over a prime field gives exact pairwise
    # uniform residues. A written zero digit is distinct from missing a band.
    prime=607
    assert all(prime%v for v in range(2,25))
    xs=[0,1,2,3,4,7,10,14,19,28]
    digits=[0,1,3,4,9,10,12,13]
    width=3
    assert not triples(digits) and 2*(2*width*max(digits)+width-1)<prime
    window={2*width*j+d:j for j in digits for d in range(width)}
    n=len(xs);m=4;degree=3;denom=prime**2
    raw=Counter()
    signatures=Counter()
    for slope in range(prime):
        for offset in range(prime):
            cells={}
            for i,x in enumerate(xs):
                label=window.get((slope*x+offset)%prime)
                if label is not None:
                    cells[label]=cells.get(label,0)|(1<<i)
            hit=sum(cells.values())
            raw[hit]+=1
            clashes=tuple(sorted(s for s in cells.values() if s.bit_count()>1))
            signatures[hit,clashes]+=1
    edges=triples(xs)
    def legal(mask):return all(mask&e!=e for e in edges)
    assert any(not legal(mask) for mask in raw)
    raw_moment=Counter()
    for hit,w in raw.items():
        for s in subsets(hit):
            if 0<s.bit_count()<=degree:raw_moment[s]+=w
    models={}
    for ids in combinations(range(n),m):
        T=sum(1<<i for i in ids)
        law=Counter()
        for (hit,clashes),w in signatures.items():
            kept=hit&T
            for s in clashes:
                if (s&T).bit_count()>1:kept&=~s
            assert legal(kept)
            law[kept]+=w
        models[T]=law
    residual=lambda law,S:raw_moment[S]-sum(w for hit,w in law.items() if hit&S==S)
    reserves={}
    targets={}
    for s in range(degree,0,-1):
        # Minimal common reserve for this finite fixture. The proof gives
        # one a priori bound independent of all local laws.
        entries=[(S,law,residual(law,S)) for T,law in models.items() for S in subsets(T)
                 if S.bit_count()==s and legal(S)]
        reserve=max(0,max(-deficit for _,_,deficit in entries)); reserves[s]=reserve
        for S,law,deficit in entries:
            law[S]+=deficit+reserve
            targets[S]=raw_moment[S]+reserve
    for T,law in models.items():
        law[0]+=2*denom-sum(law.values())
        assert min(law.values())>=0 and sum(law.values())==2*denom
        for S in subsets(T):
            if 0<S.bit_count()<=degree:
                assert sum(w for hit,w in law.items() if hit&S==S)==targets.get(S,0)
    single=Fraction(targets[1],2*denom);pair=Fraction(targets[3],2*denom)
    assert single*single<=pair<=single
    print('joint repair: prime',prime,'maps',denom,'four-site tests',len(models),
          'reserves',reserves,'singleton',single,'pair',pair,
          'tested nonempty marginal counts',sum(sum(1 for S in subsets(T) if 0<S.bit_count()<=degree)
                                               for T in models))


if __name__=='__main__':
    nine()
    finite_repair()
