"""Exact entropy checks via products of integer fibre multiplicities."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import log, prod
from phase41_carry_transition import cap


def multiplicities(counter):
    return prod(count**count for count in counter.values())


def encode(x,y,k,q):
    c=0
    parts=[]
    carries=[]
    for _ in range(k):
        a,x=x%q,x//q
        b,y=y%q,y//q
        c=(a+b+c)//q
        parts.append((a,b))
        carries.append(c)
    assert x==y==c==0
    return tuple(parts),tuple(carries)


def audit(X,Y,Z,k,q=4,ambient=False):
    S=set(Z)
    rows=[encode(x,y,k,q) for x in X for y in Y if x+y in S]
    if not rows:
        return
    assert ambient or all(cap(tuple(vals)) for vals in (X,Y,Z))
    L=len(rows)
    paths=Counter(c for v,c in rows)
    pprod=multiplicities(paths)
    comp=1
    marg=1
    for j in range(k):
        outside=Counter((c,v[:j]+v[j+1:]) for v,c in rows)
        marginals=Counter((c,v[j]) for v,c in rows)
        if not ambient:
            for (path,_),count in outside.items():
                before=0 if j==0 else path[j-1]
                assert count <= (5 if before==path[j] else 3)
        comp*=multiplicities(outside)
        marg*=multiplicities(marginals)
    bind=Fraction(pprod,comp)
    tc=Fraction(pprod**(k-1),marg)
    assert min(bind,tc)>=1
    local_sum=(8**k+2**k)//2
    if ambient:
        assert bind==tc==1
        assert L==q**k*(q**k+1)//2
    else:
        assert L**L * bind.denominator <= local_sum**L * bind.numerator
        full=q**k*(q**k+1)//2
        assert tc.numerator*L**L<=tc.denominator*full**L
    return L,(log(bind.numerator)-log(bind.denominator))/L,(log(tc.numerator)-log(tc.denominator))/L


if __name__=="__main__":
    for k in (1,2,3):
        A=range(4**k)
        print("ambient",k,audit(A,A,A,k,ambient=True))
    count=0
    caps=[s for mask in range(1,64) if cap(s:=tuple(i for i in range(6) if mask>>i&1))]
    for i,X in enumerate(caps):
        for Y in caps[i:]:
            Z=tuple(2*z+1 for z in X)
            if audit(X,Y,Z,2) is not None:
                count+=1
    print("exact cap tests with nonempty rows",count)
    for A in ((0,4,6,7,9,13,15,16,27),(0,2,3,5,9,17,19,23,24,26,30)):
        L,D,T=audit(A,A,tuple(2*z+1 for z in A),3)
        print(f"sites={len(A)} ordered rounded rows={L}, binding={D:.6f}, total correlation={T:.6f} nats")

