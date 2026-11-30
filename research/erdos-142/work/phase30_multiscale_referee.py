"""Finite referee for Independent-interval-schedules-on-near-extremal-caps.md.
Standard Python only. No random choices and no external data.
"""
from fractions import Fraction as F
from itertools import combinations

def integer_maximum(n):
    for k in range(n,0,-1):
        for subset in combinations(range(n),k):
            S=set(subset)
            if all(2*y-x not in S for x,y in combinations(subset,2)):
                return S

def modular_cap(S,p):
    return all((2*y-x)%p not in S for x in S for y in S if x!=y)

def verify():
    N,p=12,29
    T=integer_maximum(N)
    k=len(T)
    beta=F(k,p)
    assert all(2*y-x not in T for x,y in combinations(sorted(T),2)) and modular_cap(T,p)
    tests=set()
    for step in (1,2,4):
        for length in (9,12,17,20,24):
            for start in range(p):
                tests.add(frozenset((start+i*step)%p for i in range(length)))
    order=sorted(range(p),key=lambda x:(x*x%p,x))
    chain=[frozenset(order[:m]) for m in range(8,p+1)]
    tests.update(chain)
    tests=sorted(tests,key=lambda t:(len(t),tuple(sorted(t))))
    measures=[(sum(1<<x for x in a),len(a)) for a in tests]
    moments=[[0,0] for _ in measures]
    count=0;best=None
    for a in range(1,p):
        for b in range(p):
            G={(a*t+b)%p for t in T}
            assert modular_cap(G,p)
            mask=sum(1<<x for x in G)
            tally=[(mask&m).bit_count() for m,_ in measures]
            for i,x in enumerate(tally):
                moments[i][0]+=x
                moments[i][1]+=x*x
            score=max(abs(F(x*p,k*sz)-1) for x,(_,sz) in zip(tally,measures) if sz>=17)
            if best is None or score<best[0]:best=(score,a,b)
            count+=1
    assert count==p*(p-1)
    for (_,m),(s,sq) in zip(measures,moments):
        exp=F(s,count)
        assert exp==beta*m
        assert F(sq,count)-exp*exp==beta*(1-beta)*m*(p-m)/(p-1)
    print("N =",N,"p =",p,"ordinary maximum",k,"witness",sorted(T))
    print(count,"affine images are modular caps;",len(tests),"test sets match both exact moments")
    print("smallest simultaneous relative error on tests of size >=17:",best[0],
          "attained for multiplier",best[1],"offset",best[2])
if __name__=='__main__':verify()
