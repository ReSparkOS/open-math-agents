"""Exact lower bound on the number of distinct proper APs on one large shell."""
from math import isqrt
from itertools import product
from collections import defaultdict, Counter
from phase31_defect_packets import finish, words, encode

def ceil_log2(n):
    return (n-1).bit_length()

def bounds(q,k):
    d=2*k+8
    assert q>=64 and 11<=k<=q//2
    S=isqrt(q//k)
    U=isqrt(2*q)+1
    half=(q-1)//2
    centers=half-2*U+1
    assert centers>0 and (k-11)*S**2+28<=2*q-4
    # The two independent packets are classified only by these two integers.
    sig=(k*U+1)*(k*U*half+1)
    shells=(d*q+1)*(d*q*q+1)
    # Downward log rounding lower bounds; no large powers or decimal logs.
    size=(d-8)*(centers.bit_length()-1)-ceil_log2(sig*shells)
    triples=size+2*(k-11)*(S.bit_length()-1)
    return size,triples

def count_small_family():
    q,k=97,12
    steps=set()
    for j in (1,2,3):
        v=tuple(finish(q,[j],k))
        steps.update((v,v[::-1]))
    centers=[list(a)+[24]*(k-4) for a in product((23,24),repeat=4)]
    signatures=defaultdict(list)
    for v in steps:
        for b in centers:
            signatures[sum(v),sum(h*x for h,x in zip(v,b))].append((v,b))
    seen=set()
    shells=Counter()
    different=0
    for pool in signatures.values():
        for t,b in pool:
            for u,c in pool:
                X,Y,Z=words(q,t,u,b,c)
                row=tuple(encode(q,v) for v in (X,Y,Z))
                assert row not in seen and row[0]<row[1]<row[2] and row[0]+row[2]==2*row[1]
                seen.add(row)
                digit_sums={sum(v) for v in (X,Y,Z)}
                squared_sums={sum(h*h for h in v) for v in (X,Y,Z)}
                assert len(digit_sums)==len(squared_sums)==1
                assert all(sum(2*j>=q for j in v)==4 for v in (X,Y,Z))
                shells[digit_sums.pop(),squared_sums.pop()]+=1
                different+=t!=u
    assert different and len(seen)*len(signatures)>=(len(steps)*len(centers))**2
    print("Independent paired packet replay:",len(seen),"distinct proper APs on",
          len(shells),"shells;",different,"use two different vectors of steps.")

if __name__=='__main__':
    count_small_family()
    for m in (40,100,200,800,2000):
        q=2**m; k=m//2
        nlog=(2*k+8)*m
        size,t=bounds(q,k)
        print("log2 q",m,"d",2*k+8,"lower bound on log2 shell size",size,
              "lower bound on log2(AP count / size) / log2 N",
              f"{(1000000*(t-nlog))//nlog}/1000000")
