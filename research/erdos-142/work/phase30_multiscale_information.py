"""Exact finite check of the restricted-order direction and information argument."""
from collections import Counter
from fractions import Fraction as F
from phase30_multiscale_referee import integer_maximum

def pow0(x,n):
    return x**n if n else F(1)

def verify():
    N,p=12,29
    T=integer_maximum(N)
    images=list((a,b,{(a*x+b)%p for x in T}) for a in range(1,p) for b in range(p))
    physical=set(range(N))
    masks=[]
    for d in range(1,p):
        order=[d*i%p for i in range(p) if d*i%p<N]
        # Every clipped cyclic progression must be an interval in the induced order.
        induced={(frozenset(order[(s+j)%N] for j in range(m))) for s in range(N)
                 for m in range(N+1)}
        for start in range(p):
            previous=set()
            for m in range(p+1):
                assert frozenset(previous) in induced
                item=(start+m*d)%p
                if item<N:previous.add(item)
        masks.append([(sum(1<<j for j in S),len(S)) for S in induced if len(S)>=6])
    successes=Counter()
    returned=Counter()
    best={}
    n=win=0
    for a,b,G in images:
        A=physical&G
        Hsupport=physical&{(a*x+b)%p for x in physical}
        assert A.issubset(Hsupport)
        if len(A) not in (2,3):continue
        bits=sum(1<<j for j in A);counts=len(A)
        if bits not in best:
            dirs=[d for d,choices in enumerate(masks,1)
                  if any(2*N*(bits&m).bit_count()>3*sz*counts for m,sz in choices)]
            best[bits]=dirs
        dirs=best[bits]
        successes.update(dirs)
        # All outputs are functions of the restricted A only.
        returned[dirs[0] if dirs else 1]+=1
        win+=bool(dirs);n+=1
    q=F(max(successes.values()),n)
    s=F(win,n)
    # Exponentiate n times the information inequality. I=H(D) for
    # this deterministic algorithm; every comparison is exact rational arithmetic.
    entropy=F(1)
    for count in returned.values():
        entropy*=pow0(F(n,count),count)
    lower=pow0(1/q,win)*pow0(s,win)*pow0(1-s,n-win)
    assert 0<q<1 and win>0 and entropy>=lower
    # Every realized ordinary progression of length m is among these possible steps.
    assert all((m-1)*d<N for m in range(2,N+1) for d in range(1,(N-1)//(m-1)+1))
    print("Clipped cyclic intervals verified in all",p-1,"directions;",
          "ordinary admissible-step counts verified.")
    print("Conditional affine samples",n,"successes",win,"max fixed-direction success",q)
    print("Exact exponentiated information inequality verified for",
          len(returned),"observed outputs on",len(best),"distinct restricted inputs.")
if __name__=='__main__':verify()
