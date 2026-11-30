"""Finite exact checks for the local unit-second-difference relaxation. Standard library."""

from fractions import Fraction
from itertools import combinations
from math import lcm


def rows(sites):
    sites=set(sites)
    return [(a,b,2*b-a) for a,b in combinations(sorted(sites),2) if 2*b-a in sites]


def small_model(sites):
    """A rational kernel basis and a small injective integer specialization."""
    w=len(sites)
    index={x:i for i,x in enumerate(sites)}
    mat=[]
    for a,b,c in rows(sites):
        row=[Fraction(0)]*w
        for x,v in ((a,1),(b,-2),(c,1)):
            row[index[x]]=Fraction(v)
        mat.append(row)
    pivots=[]
    for col in range(w):
        r=len(pivots)
        pivot=next((i for i in range(r,len(mat)) if mat[i][col]),None)
        if pivot is None:
            continue
        mat[r],mat[pivot]=mat[pivot],mat[r]
        mat[r]=[x/mat[r][col] for x in mat[r]]
        for i in range(len(mat)):
            if i!=r:
                mult=mat[i][col]
                mat[i]=[v-mult*x for v,x in zip(mat[i],mat[r])]
        pivots.append(col)
    basis=[]
    for col in range(w):
        if col in pivots:
            continue
        v=[Fraction(0)]*w
        v[col]=1
        for r,pivot in enumerate(pivots):
            v[pivot]=-mat[r][col]
        den=lcm(*(a.denominator for a in v))
        basis.append([int(a*den) for a in v])
    pairs=list(combinations(range(w),2))
    assert all(any(v[i]!=v[j] for v in basis) for i,j in pairs)
    result=[0]*w
    for t,v in enumerate(basis):
        ready=[(i,j) for i,j in pairs
               if v[i]!=v[j] and all(u[i]==u[j] for u in basis[t+1:])]
        k=next(h for h in range(1+len(pairs)) if all(
            result[i]+h*v[i]!=result[j]+h*v[j] for i,j in ready))
        result=[a+k*b for a,b in zip(result,v)]
    return dict(zip(sites,result))


def small_prime(labels):
    p=3
    while True:
        if all(p%d for d in range(2,int(p**0.5)+1)) and len({x%p for x in labels})==len(labels):
            return p
        p+=2


def test_local_model(sites):
    idx=small_model(sites)
    p=small_prime(idx.values())
    targets=rows(sites)
    assert len(set(idx.values()))==len(sites)
    for a,b,c in targets:
        assert idx[a]+idx[c]==2*idx[b]
    # Use the quadratic profile as a witness; this is not an optimization of K(p).
    f=[i*(i-1)//2 for i in range(p)]
    tilt=2+4*max(f)
    g=[x+tilt*i for i,x in enumerate(f)]
    assert not rows(g)
    success=sum(f[a]+f[c]-2*f[b]==1 for a,b,c in rows(range(p)))
    counts=[0]*len(targets)
    for d in range(1,p):
        for offset in range(p):
            label={x:g[(d*h+offset)%p] for x,h in idx.items()}
            for j,(a,b,c) in enumerate(targets):
                gain=label[a]+label[c]-2*label[b]
                assert gain!=0
                counts[j]+=gain==1
    assert all(n==2*success for n in counts)
    print(f"local sites={len(sites)} index APs={len(targets)} prime={p} "
          f"all exact marginals={Fraction(2*success,p*(p-1))}")


def test_upper(m,p,w):
    targets=rows(range(m))
    counts=[0]*len(targets)
    for d in range(1,p):
        for offset in range(p):
            chart={x:(d*x+offset)%p for x in range(m) if (d*x+offset)%p < w}
            for a,b,c in combinations(sorted(chart),3):
                assert (a+c==2*b)==(chart[a]+chart[c]==2*chart[b])
                assert (2*a==b+c)==(2*chart[a]==chart[b]+chart[c])
                assert (2*c==a+b)==(2*chart[c]==chart[a]+chart[b])
            for i,r in enumerate(targets):
                counts[i]+=all(x in chart for x in r)
    assert set(counts)=={2*len(rows(range(w)))}
    print(f"upper charts m={m} p={p} w={w} global APs={len(targets)} "
          f"exact coverage={counts[0]}/{p*(p-1)}")


if __name__=="__main__":
    for w in (3,5,7):
        test_upper(9,19,w)
    test_local_model([0,1,2,4,8,16,32])
    test_local_model([0,1,4,6,8,10,12])
    common=2*3*5*7*11*13*17*19*23*29*31*37*41*43
    test_local_model([common*x for x in (1,3,5,7,9,11,13,15)])
