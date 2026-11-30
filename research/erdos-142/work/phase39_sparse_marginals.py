"""Exact finite checks for the affine averaging and sparse marginal bound."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from phase37_upper_ternary_shifts import digits

def configurations(n,k):
    return [w for w in product(range(3),repeat=n) if sum(bool(x) for x in w)<=k]

def phase(word,frequency):
    return sum(x*t for x,t in zip(word,frequency))%3

def verify(n,p,cap,k):
    N=3**n
    assert p>2*(max(cap)-min(cap)) and N<=p
    assert all(p%j for j in range(2,int(p**.5)+1))
    assert all(2*y-x not in cap and 2*x-y not in cap for x,y in combinations(cap,2))
    words=[digits(j,n) for j in range(N)]
    freqs=configurations(n,k)
    m=len(freqs)
    assert m==sum(comb(n,i)*2**i for i in range(k+1))
    phase_tables=[[phase(w,f) for w in words] for f in freqs[1:]]
    density=F(len(cap),p)
    predicted0=density*(1-density)*(p-N)/(N*(p-1))
    predicted1=density*(1-density)*p/(N*(p-1))
    sum0=sum1=0
    number=p*(p-1)
    best=None
    for a in range(1,p):
        unshifted=[a*x%p for x in cap]
        for b in range(p):
            A=[y for x in unshifted if (y:=(x+b)%p)<N]
            v0=(p*len(A)-N*len(cap))**2
            v1=0
            for row in phase_tables:
                v=[0,0,0]
                for x in A:v[row[x]]+=1
                v1+=p*p*(sum(t*t for t in v)-v[0]*v[1]-v[1]*v[2]-v[2]*v[0])
            sum0+=v0
            sum1+=v1
            if p*len(A)>=N*len(cap) and (best is None or v0+v1<best[0]):
                best=v0+v1,a,b,A
    normalizer=p*p*N*N
    assert F(sum0,number*normalizer)==predicted0
    assert F(sum1,number*normalizer)==(m-1)*predicted1
    energy,a,b,A=best
    lower=F(energy,normalizer)
    assert lower<=predicted0+(m-1)*predicted1
    worst=F(0)
    for J in combinations(range(n),k):
        for tags in product(range(3),repeat=k):
            count=sum(all(words[x][i]==v for i,v in zip(J,tags)) for x in A)
            err=abs(F(count,3**(n-k))-density)
            worst=max(worst,err)
            assert err**2<=3**k*lower
    print(f'N={N}, p={p}, |C|={len(cap)}, k={k}, all {number} affine maps, '
          f'{m} frequencies; sample map {(a,b)} keeps {len(A)} points, energy {lower}, largest atom error {worst}')

if __name__=='__main__':
    verify(2,19,{0,1,3,4},1)
    verify(3,59,{0,2,3,7,8,10,15,19,21,24,26},2)
    r=F(7,36)
    ratio=(1+2*r)**25*(3/r)**7/3**25
    assert ratio<1
    print('exact 7/25 exponent certificate:',ratio,'< 1')
    sharper=F(11)**19*F(7,15)**60
    assert sharper<1
    print('weight-separated 19/60 certificate:',sharper,'< 1')

