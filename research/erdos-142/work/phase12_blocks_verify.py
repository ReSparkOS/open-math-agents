"""Exact subgroup-block and AP-deleted Bernoulli checks. Standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb,prod


def edges(t,p):
    inv2=(p+1)//2
    return sum((a+b)*inv2%p in t for a,b in combinations(t,2))


def monomials(p):
    return [s for n in range(3) for s in combinations(range(p),n)]


def partitions(mon,p,group):
    # T is the translation subgroup, H the nonzero dilations and G the full affine group.
    shifts=range(p) if group!='H' else (0,)
    slopes=range(1,p) if group!='T' else (1,)
    groups={}
    for i,s in enumerate(mon):
        key=min(tuple(sorted((a*x+b)%p for x in s)) for a in slopes for b in shifts)
        groups.setdefault(key,[]).append(i)
    return list(groups.values())


def restrict(matrix,orbits):
    return [[sum(matrix[i][j] for i in s for j in t) for t in orbits] for s in orbits]


def determinant(A):
    """Fraction-free elimination with exact divisions and row pivoting."""
    A=[row[:] for row in A]
    sign=previous=1
    for k in range(len(A)-1):
        i=next((i for i in range(k,len(A)) if A[i][k]),None)
        if i is None:return 0
        if i!=k:
            A[i],A[k]=A[k],A[i];sign=-sign
        pivot=A[k][k]
        for j in range(k+1,len(A)):
            for l in range(k+1,len(A)):
                q,r=divmod(pivot*A[j][l]-A[j][k]*A[k][l],previous)
                assert not r
                A[j][l]=q
        previous=pivot
    return sign*A[-1][-1]


def exact_decomposition(p):
    mon=monomials(p)
    @lru_cache(maxsize=None)
    def moment(t):
        if edges(t,p):return 0
        key=min(tuple(sorted((a*x+b)%p for x in t)) for a in range(1,p) for b in range(p))
        return (sum((23**i)*(v+1) for i,v in enumerate(key))+2*len(t)+17)%59-27
    M=[[moment(tuple(sorted(set(s)|set(t)))) for t in mon] for s in mon]
    orbits={mode:partitions(mon,p,mode) for mode in ('T','H','G')}
    n=(p-1)//2
    assert [len(orbits[m]) for m in ('T','H','G')]==[n+2,n+4,3]
    for x in (-19,7):
        A=[[x*int(i==j)-v for j,v in enumerate(row)] for i,row in enumerate(M)]
        det=determinant(A)
        def restricted(mode):
            blocks=orbits[mode]
            return F(determinant(restrict(A,blocks)),prod(map(len,blocks)))
        T,H,G=map(restricted,('T','H','G'))
        assert G and det and det*G**(p-1)==T*H**(p-1)
    print('characteristic determinant identity at two arguments:',p,'matrix dimension',len(M))


def geometry(p):
    # Affine 2-transitivity allows the row under test to be {0,1}.
    pairs=list(combinations(range(p),2))
    def link(i,e):
        return i not in e and edges((*e,i),p)==1
    edge=(0,1)
    overlap=0; twice=0
    for q in pairs:
        U=tuple(sorted(set(edge+q)))
        t=edges(U,p)
        if len(U)==3 and t:overlap+=1
        if len(U)==4:
            assert t<=2
            twice+=max(0,t-1)
    assert (overlap,twice)==(6,18)
    assert sum(link(0,q) for q in pairs)==3*(p-1)//2
    assert sum(link(0,q) and link(1,q) for q in pairs)==3
    assert sum(link(i,edge) for i in range(p))==3
    for z in (F(1,100),F(1,12),F(1,3)):
        ds=z*(1-z)
        row=ds**2-6*(1-2*z)*z**3+18*z**4
        gram=comb(p,2)*row
        cov=-3*comb(p,2)*z**3
        variance=p*ds
        cubic=2-18*z+78*z*z-(9*p+53)*z**3
        assert (gram*variance-cov**2)==comb(p,2)*p*z**3*cubic/2
    print('incidence rows verified:',p)


if __name__=='__main__':
    for p in (5,7,11,13):exact_decomposition(p)
    for p in (11,13,17,19,37,197,211):geometry(p)
    z=F(1,12)
    assert 1/z**3-9/z**2+39/z-31==869
    assert 2-16*z-46*z*z>0 and 2*869<9*(197-1)
