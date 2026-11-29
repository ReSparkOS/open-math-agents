"""Direct coordinate audit of orbit representatives, opposite pairs and rejected triples.

This verifies all stored primal layers and final obstructions. Completeness of
the input lists belongs to the two exhaustive generators or their separate replay.
No generator is imported. All masks use bit index 7*x+y.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def records(name):
    return [tuple(map(int,line.split())) for line in Path(__file__).with_name(name).read_text().splitlines()]


@lru_cache(maxsize=None)
def sites(mask):
    assert mask>=0 and mask.bit_length()<=49
    return frozenset(divmod(k,7) for k in range(49) if mask>>k&1)


def midpoint(a,b):
    return ((4*(a[0]+b[0]))%7,(4*(a[1]+b[1]))%7,(2*(a[2]+b[2]))%3)


def audit(pts):
    pairs={p:[] for p in pts}
    for a,b in combinations(pts,2):
        mid=midpoint(a,b)
        if mid in pairs:
            pairs[mid].append((a,b))
    active=set(pts)
    layers=[]
    while active:
        free={p for p in active if not any(a in active and b in active for a,b in pairs[p])}
        if not free:
            for p in active:
                assert any(a!=b and midpoint(a,b)==p and a in active and b in active for a,b in pairs[p])
            break
        layers.append(free)
        active-=free
    return layers,active


if __name__=='__main__':
    reps=records('phase7_seven_orbits.txt')
    opposites=records('phase7_seven_opposites.txt')
    candidates=records('phase7_three_candidates.txt')
    assert len(reps)==89 and len(opposites)==50 and len(candidates)==2307
    for mask,top in reps:
        s=sites(mask)
        assert len(s)==19
        layers,core=audit({(x,y,0) for x,y in s})
        assert not core and sites(top)=={(x,y) for x,y,z in layers[0]}
    for mask,opposite,holes in opposites:
        B,D=sites(mask),sites(opposite)
        assert len(B)==len(D)==19 and B.isdisjoint(D)
        assert not audit({(x,y,0) for x,y in D})[1]
        absent={(a,b) for a in range(7) for b in range(7)
                if all(((2*a+x)%7,(2*b+y)%7) not in B for x,y in D)}
        assert absent==sites(holes)=={(0,0)}
    hist=Counter()
    unique=set(candidates)
    for a,b,c in unique:
        P={(x,y,k) for k,m in enumerate((a,b,c)) for x,y in sites(m)}
        assert len(P)==57
        layers,core=audit(P)
        assert core and {p for p in layers[0] if p[2]==0}=={(0,0,0)}
        hist[len(core)]+=1
    print('PASS.',len(reps),'representatives;',len(opposites),'opposite pairs;',
          len(candidates),'screen records;',len(unique),'distinct strict-core triples.')
    print('Core-size histogram',dict(sorted(hist.items())))
