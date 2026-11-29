from collections import Counter
from itertools import combinations
import time

def diffs(S):
    return Counter(j-i for i,j in combinations(sorted(S),2))
def oriented_aps(S):
    S=set(S)
    return {(i,j,2*j-i) for i,j in combinations(sorted(S),2) if 2*j-i in S}
def turnpike(D,n):
    N=max(D); D=D.copy()
    del D[N]
    def search(placed):
        if not D:
            if len(placed)==n:
                yield tuple(sorted(placed))
            return
        last=max(D)
        for x in {last,N-last}-set(placed):
            delta=Counter(abs(x-y) for y in placed)
            if delta<=D:
                D.subtract(delta)
                for v in delta:
                    if not D[v]: del D[v]
                yield from search(placed+(x,))
                D.update(delta)
    return search((0,N))
def free_seeds(N):
    stop=(1<<(N+1))-1
    def extend(bits,avail):
        if bits.bit_count()>=6:
            yield tuple(i for i in range(N+1) if bits>>i&1)
        while avail:
            new=avail&-avail
            avail-=new
            k=new.bit_length()-1; blocked=0
            for i in range(N+1):
                if not bits>>i&1: continue
                if (i+k)%2==0:blocked|=1<<((i+k)//2)
                if 2*i>=k:blocked|=1<<(2*i-k)
                if 2*k>=i:blocked|=1<<(2*k-i)
            yield from extend(bits|new,avail&~blocked)
    bits=(1<<N)|1
    yield from extend(bits,stop&~bits&~(1<<(N//2) if N%2==0 else 0))
best=(-1,None); start=time.monotonic()
for N in range(8,26):
    hits=0
    for S in free_seeds(N):
        if tuple(N-x for x in reversed(S))<S: continue
        if len(S)/(2*N+1)<best[0]:continue
        for T in set(turnpike(diffs(S),len(S))):
            if S==T or tuple(N-x for x in reversed(S))==T:continue
            ap=oriented_aps(T)
            if ap:
                hits+=1
                if len(S)/(2*N+1)>best[0]:
                    best=len(S)/(2*N+1),(N,S,T,sorted(ap))
    print(N,hits,best,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>90:break
