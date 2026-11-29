"""Full-PSD referee for the signed-Fourier construction, rational arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,product
from math import prod
import sys


DEN=10000
FREQ=(-2,-1,0,1,2)
CO={-2:-1,-1:2,0:2,1:2,2:-1}  # coefficients of 2F


def pd(A):
    """Integer Bareiss LDL test. Strictly positive leading minors prove PD."""
    A=[r[:] for r in A]
    previous=1
    for k in range(len(A)-1):
        pivot=A[k][k]
        assert pivot>0,(k,'nonpositive pivot',pivot)
        for i in range(k+1,len(A)):
            for j in range(i,len(A)):
                q,r=divmod(pivot*A[i][j]-A[i][k]*A[k][j],previous)
                assert not r
                A[j][i]=A[i][j]=q
        previous=pivot
    assert A[-1][-1]>0


def audit(p):
    assert p>=11 and all(p%i for i in range(2,int(p**.5)+1))
    inv={j:pow(j,-1,p) for j in range(1,p)}
    mon=[s for k in range(3) for s in combinations(range(p),k)]
    @lru_cache(maxsize=None)
    def canon(s):
        if len(s)<=1:return () if not s else (0,)
        # a basis element plus one difference determine an affine reparametrization.
        return min(tuple(sorted((t-a)*inv[(b-a)%p]%p for t in s)) for a in s for b in s if a!=b)
    resonances=[[v for v in product(FREQ,repeat=k) if sum(v)%p==0] for k in range(5)]
    quartets=Counter()
    @lru_cache(maxsize=None)
    def moment(t):
        k=len(t)
        numerator=sum(prod(CO[v] for v in vs) for vs in resonances[k]
                      if sum(v*i for v,i in zip(vs,t))%p==0)
        forbidden=any((a+b)*inv[2]%p in t for a,b in combinations(t,2))
        if k==3:assert numerator==(0 if forbidden else 8)
        if k==4:
            if not forbidden:assert 16<=numerator<=16*256
            quartets[(forbidden,numerator)]+=1
        return 0 if forbidden else numerator*(2*DEN)**(4-k)
    def y(s):return moment(canon(s))
    denom=(2*DEN)**4
    count=[]
    for mode in ('T','H'):
        classes={}
        for s in mon:
            key=(min(tuple(sorted((x+b)%p for x in s)) for b in range(p)) if mode=='T'
                 else min(tuple(sorted(a*x%p for x in s)) for a in range(1,p)))
            classes.setdefault(key,[]).append(s)
        orbits=list(classes.values())
        matrix=[[len(O)*sum(y(tuple(sorted(set(O[0])|set(v)))) for v in Q)
                 for Q in orbits] for O in orbits]
        assert matrix==list(map(list,zip(*matrix)))
        pd(matrix)
        count.append(len(matrix))
    # All four-site exact-pattern laws, including holes; use affine representatives.
    quartet_shapes={canon((0,1,a,b)) for a,b in combinations(range(2,p),2)}
    for t in quartet_shapes:
        for k in range(5):
            for s in combinations(t,k):
                rest=tuple(a for a in t if a not in s)
                mass=sum((-1)**j*y(tuple(sorted(s+r))) for j in range(len(rest)+1)
                         for r in combinations(rest,j))
                assert mass>=0
    u=Fraction(y((0,)),denom);v=Fraction(y((0,1)),denom)
    assert u==Fraction(1,DEN) and v==u**2
    assert p*u+p*(p-1)*v-p*p*u*u==p*u*(1-u)
    print('p',p,'strict PD blocks',count,'quartet orbit count',len(quartet_shapes),
          'raw AP-free quartet range',min(z for bad,z in quartets if not bad),
          max(z for bad,z in quartets if not bad),'over 16',flush=True)


if __name__=='__main__':
    for p in map(int,sys.argv[1:] or [11,13,17,37,61,101]):audit(p)
