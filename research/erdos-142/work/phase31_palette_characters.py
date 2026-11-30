"""Check linear small-ball counts, one modular projected cap, and threshold arithmetic."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from random import Random


def exhaustive_first_moment(p,dimension,coordinates,radius):
    vectors=list(product(range(p),repeat=dimension))
    steps=vectors[1:]
    rows=list(product(range(p),repeat=dimension))
    masks=[]
    for row in rows:
        mask=0
        for i,v in enumerate(steps):
            residue=(2*sum(a*b for a,b in zip(row,v)))%p
            if min(residue,p-residue)<=radius:mask|=1<<i
        masks.append(mask)
    total=good=0
    for matrix in product(masks,repeat=coordinates):
        hits=(1<<len(steps))-1
        for mask in matrix:hits&=mask
        total+=hits.bit_count();good+=not hits
    count=len(rows)**coordinates
    expected=(p**dimension-1)*Q(2*radius+1,p)**coordinates
    assert Q(total,count)==expected
    assert expected>=1 or good>0
    return count,expected,good


def finite_cap():
    p,d,m,r=29,2,4,2
    vectors=list(product(range(p),repeat=d))
    rng=Random(14231)
    while True:
        rows=[(rng.randrange(p),rng.randrange(p)) for _ in range(m)]
        vals=[tuple((a*x+b*y)%p for a,b in rows) for x,y in vectors]
        if all(any(min((2*t)%p,(-2*t)%p)>r for t in z) for z in vals[1:]):break
    # Half-cube in boxes of period 2p, translated by a reproducible offset.
    width=2*(r+1)**2
    best=[]
    for _ in range(50):
        off=[rng.randrange(2*p) for _ in range(m)]
        levels={}
        for x,z in zip(vectors,vals):
            s=[(u+2*t)%(2*p) for u,t in zip(off,z)]
            if max(s)<p:
                level=2*sum(a*a for a in s)//width
                levels.setdefault(level,[]).append(x)
        for points in levels.values():
            if len(points)>len(best):best=points
    selected=set(best)
    for a in selected:
        for b in selected:
            if a!=b:assert tuple((2*u-v)%p for u,v in zip(a,b)) not in selected
    return rows,sorted(best)


def main():
    for example in [(3,2,4,0),(5,2,3,0),(7,1,3,1)]:
        count,expected,good=exhaustive_first_moment(*example)
        print('p,d,M,r:',example,'matrices',count,'first moment',expected,'good',good)
    c=Q(2646363597,10**9)
    # λ+c sqrt(λ) < 1 is equivalent to c² λ < (1−λ)² for λ∈(0,1).
    for lam,ok in [(Q(11247627,10**8),True),(Q(11247628,10**8),False)]:
        assert (c*c*lam < (1-lam)**2) == ok
    lam=1/c**2
    assert Q(142791045136,10**12)<lam<Q(142791045137,10**12)
    assert c/2>1
    print('guaranteed limiting dimension fraction bracket: (0.142791045136,0.142791045137)')
    print('half-cube fraction bracket: (0.11247627,0.11247628)')
    rows,cap=finite_cap()
    print('p=29 search: matrix',rows,'resulting cap',len(cap),cap)


if __name__=='__main__':main()
