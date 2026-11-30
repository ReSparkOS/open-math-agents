"""Exact finite checks for convex modular sections and the cubic CRT example."""
from itertools import product,combinations
from math import prod
from fractions import Fraction as F


def convex_example(r):
    b=3
    points=[x for x in range(b**r)
            if all((x%(b**(i+1)))*3<2*b**(i+1) for i in range(r))]
    assert len(points)==2**r
    A=set(points)
    assert all((x+z)%2 or (x+z)//2 not in A for x,z in combinations(A,2))
    labels={(x%2,tuple((x//b**(i+1))%2 for i in range(r))) for x in A}
    assert len(labels)==len(A)
    return len(A)


def encoding(v,primes):
    N=prod(primes)
    return sum(b*(N//p)*pow(N//p,-1,p) for b,p in zip(v,primes))%N


def ternary_score(a,primes):
    # The only residues queried here are 0, 1, and the inverse of 2.
    # On these the stated cosine functions have values 1, 1, and 0 exactly.
    accepted=0
    for p in primes:
        if a%p in (0,1):
            accepted+=1
        else:
            assert a%p==(p+1)//2
    return F(accepted,len(primes))**3


def coded_example():
    ps=(3,5,7,11,13,17,19,23,29)
    r=len(ps)
    code=[]
    for word in product((0,1),repeat=r):
        if all(sum(x!=y for x,y in zip(word,w))>=r//3 for w in code):
            code.append(word)
    N=prod(ps)
    A={encoding(w,ps) for w in code}
    assert len(A)==len(code)
    inv2=(N+1)//2
    assert all(ternary_score(x,ps)==1 for x in A)
    largest=F(0)
    for x,z in combinations(A,2):
        y=(x+z)*inv2%N
        assert y not in A
        s=ternary_score(y,ps)
        assert s<=F(8,27)<F(1,3)
        largest=max(largest,s)
    extra=next(encoding(w,ps) for w in product((0,1),repeat=r) if w not in code)
    assert extra not in A and ternary_score(extra,ps)==1
    return len(A),N,largest


def dimension_counts():
    # Check the exponential generating bound in the proof using the
    # exact rational t=1/2 (T=1). The finite set is a signed l1 ball.
    cases=0
    for r in range(1,5):
        for m in range(1,6):
            ball=sum(sum(map(abs,z))<=m for z in product(range(-m,m+1),repeat=r))
            assert ball<=2**m*3**r
            cases+=1
    return cases


def interpolation_example():
    # N=31 is prime. In the basis 1,w,...,w^29 the power w^30 is
    # -sum(w^j,0<=j<30), so evaluation of the Fourier kernel is integral.
    N,b,r=31,8,2
    A={1+sum(c*3**i for i,c in enumerate(word)) for word in product((0,1),repeat=3)}
    frequencies=[(k%b,k//b) for k in range(N)]
    assert all(k==i+b*j for k,(i,j) in enumerate(frequencies))
    radius=max(map(sum,frequencies))
    assert radius<=r*(b-1)
    for y in range(1,N+1):
        coeff=[0]*N
        for x in A:
            for i,j in frequencies:
                coeff[(i+b*j)*(y-x)%N]+=1
        reduced=[c-coeff[-1] for c in coeff[:-1]]
        assert reduced==[N*int(y in A)]+[0]*(N-2)
    assert all((x+z)%2 or (x+z)//2 not in A for x,z in combinations(A,2))
    return N,len(A),r,radius


if __name__=="__main__":
    print("ternary convex boxes with r=1..7:",[convex_example(r) for r in range(1,8)])
    print("cubic CRT classifier: code size, modulus, largest off-diagonal value",coded_example())
    print("signed frequency-ball checks:",dimension_counts())
    print("exact Fourier interpolation: modulus, occupied sites, generators, actual radius",
          interpolation_example())
