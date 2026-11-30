"""Exact finite tests of independent high cap translations and per-output lifts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def is_cap(values,p=None):
    values=set(values)
    for x,z in combinations(values,2):
        if p is None:
            if (x+z)%2==0 and (x+z)//2 in values:
                return False
        elif (x+z)*pow(2,-1,p)%p in values:
            return False
    return True


def coarse(roles,p):
    assert all(is_cap(role,p) for role in roles)
    assert len({len(role) for role in roles})==1
    X,Y,Z=roles
    return {(a,b) for a,b in product(X,Y) if (a+b)%p in Z}


def fibers(p,addresses,high,shifts):
    return tuple(sorted(a+p*((u+t)%p)
                        for a,t in zip(addresses,shifts) for u in high))


def inspect(p,roles,R,inputs,zbase,bits):
    X,Y=inputs
    Z={z+p*p*bit for z,bit in zip(zbase,bits)}
    h=len(roles[0])
    assert len(X)==len(Y)==len(Z)==h*h
    assert all(is_cap(S) for S in (X,Y,Z))
    assert {z%(p*p) for z in Z}==set(zbase)
    assert max(X)<p*p and max(Y)<p*p and max(Z)<2*p*p
    assert all(Counter(z%p for z in S)=={a:h for a in addr}
               for S,addr in zip((X,Y,Z),roles))
    edges={(x,y) for x,y in product(X,Y) if x+y in Z}
    by_bucket=Counter((x%p,y%p) for x,y in edges)
    assert set(by_bucket)<=R
    best=max(by_bucket.values(),default=0)
    assert len(R)*best>=len(edges)
    if edges:
        gain=F(best,h*h)/F(len(edges),h**4)
        assert gain>=F(h*h,len(R))
    return edges,Z,best


def small_complete():
    p=3
    roles=((0,1),(0,2),(1,2))
    high=(0,1)
    R=coarse(roles,p)
    h=len(high)
    seen=Counter()
    n=0
    totals=Counter()
    min_gain=None
    for shifts in product(range(p),repeat=sum(map(len,roles))):
        X,Y,Zbase=[fibers(p,addresses,high,shifts[j*h:(j+1)*h])
                   for j,addresses in enumerate(roles)]
        for bits in product(range(2),repeat=len(Zbase)):
            edges,Z,best=inspect(p,roles,R,(X,Y),Zbase,bits)
            n+=1
            totals[len(edges)]+=1
            seen.update(edges)
            if edges:
                gain=F(best*h*h,len(edges))
                min_gain=gain if min_gain is None else min(min_gain,gain)
    rate=F(h,p)**3/2
    for x,y in product(range(p*p),repeat=2):
        assert F(seen[x,y],n)==(rate if (x%p,y%p) in R else 0)
    # These tests use integer sums, including the upper output half.
    windows=[
        (range(9),range(9),range(18)),
        (range(0,9,2),range(1,9,2),range(5,18,2)),
        (range(1,9,3),range(2,9,3),range(3,18,3)),
        (range(5),range(4,9),range(8,13)),
    ]
    means=[]
    for I,J,K in windows:
        V=[(x,y) for x,y in product(I,J) if x+y in K and (x%p,y%p) in R]
        mean=F(sum(seen[x,y] for x,y in V),n)
        assert mean==len(V)*rate
        means.append((len(V),str(mean)))
    print(f'p=3 full ensemble: {n} objects, E0={len(R)}, per-compatible-physical-pair rate={rate}, '
          f'window (coarse potential, mean integer edges)={means}')
    print('  total edge-count histogram:',sorted(totals.items()),
          'minimum gain on nonempty objects:',min_gain,'guarantee:',F(h*h,len(R)))


def marginal(p,roles,high):
    R=coarse(roles,p)
    h=len(high)
    assert len(roles[0])==h and is_cap(high,p)
    options=[{(u+t)%p for u in high} for t in range(p)]
    # For each physical high-digit pattern, exhaust ALL relevant three independent
    # translations and the single relevant fair bit. Address translations are
    # role-specific even where two or three low digits are the same.
    cases=0
    for i,j,lowcarry in product(range(p),range(p),range(2)):
        total=i+j+lowcarry
        k=total%p
        upper=total//p
        hits=sum(i in U and j in V and k in W and t==upper
                 for U,V,W,t in product(options,options,options,range(2)))
        assert hits==h**3
        cases+=1
    print(f'p={p} local experiment: {cases} high-digit/carry patterns, each checked '
          f'across {2*p**3} equiprobable assignments; hit fraction {F(h,p)**3/2}, E0={len(R)}')


def scan_windows(p,R,edges,rate):
    # All starts, common strides 1,...,8, and independent lengths 2,3,4.
    # K intervals missing I+J have both measured and potential counts zero.
    checked=potential_nonempty=0
    largest=F(0)
    details=None
    limit=p*p
    for d in range(1,9):
        aps=[(a,l,tuple(a+d*i for i in range(l))) for l in (2,3,4)
             for a in range(limit-d*(l-1))]
        for a,la,I in aps:
            for b,lb,J in aps:
                low=a+b
                span=la+lb-1
                pot=[0]*span
                obs=[0]*span
                for i,x in enumerate(I):
                    for j,y in enumerate(J):
                        pot[i+j]+=((x%p,y%p) in R)
                        obs[i+j]+=((x,y) in edges)
                for lz in (2,3,4):
                    lo=max(1-lz,-(low//d))
                    hi=min(span-1,(2*limit-1-low)//d-lz+1)
                    for start in range(lo,hi+1):
                        left=max(0,start)
                        right=min(span,start+lz)
                        v=sum(pot[left:right])
                        e=sum(obs[left:right])
                        assert 0<=e<=v
                        checked+=1
                        if v:
                            potential_nonempty+=1
                            diff=abs(e*rate.denominator-v*rate.numerator)
                            if diff>largest:
                                largest=diff
                                details=(d,a,la,b,lb,low+start*d,lz,e,v)
    # Reconstruct the largest-deviation triple using an independent integer scan.
    d,a,la,b,lb,c,lc,reported_e,reported_v=details
    I=range(a,a+d*la,d); J=range(b,b+d*lb,d); K=range(c,c+d*lc,d)
    assert reported_e==sum(x in I and y in J and x+y in K for x,y in edges)
    assert reported_v==sum((x%p,y%p) in R and x+y in K for x,y in product(I,J))
    print(f'  {checked} skew windows with K meeting I+J; {potential_nonempty} with coarse potential; '
          f'largest |observed-ensemble mean|={F(largest,rate.denominator)}; '
          f'(step,a,lenI,b,lenJ,c,lenK,observed,potential)={details}')


def one_sample():
    p=7
    roles=((0,1,3),(1,2,4),(0,1,3))
    high=(0,1,3)
    R=coarse(roles,p)
    rng=Random(142)
    X,Y,Zbase=[fibers(p,T,high,[rng.randrange(p) for _ in T]) for T in roles]
    bits=[rng.randrange(2) for _ in Zbase]
    edges,Z,best=inspect(p,roles,R,(X,Y),Zbase,bits)
    assert edges
    h=len(high)
    print(f'p=7 seeded realization: X={list(X)}, Y={list(Y)}, Z={sorted(Z)}')
    print(f'  coarse E0={len(R)}, full edges={len(edges)}, best class edges={best}, '
          f'occupied gain={F(best*h*h,len(edges))}, guaranteed >={F(h*h,len(R))}')
    scan_windows(p,R,edges,F(h,p)**3/2)


if __name__=='__main__':
    small_complete()
    marginal(5,((0,2),(1,3),(0,3)),(0,2))
    marginal(7,((0,1,3),(1,2,4),(0,1,3)),(0,1,3))
    one_sample()
