"""Check empirical reflection sampling on Z with the unnormalized counting L2 norm."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def is_cap(sites):
    return all((a+b) % 2 or (a+b)//2 not in sites for a,b in combinations(sites,2))


def histogram(centers, sites):
    """Unnormalized empirical F on every point of Z, with repeated centers allowed."""
    return Counter(2*c-x for c in centers for x in sites)


def shifted(hist, step):
    return {b+step:value for b,value in hist.items()}


def squared_distance(left, right, left_scale=1, right_scale=1):
    return sum((left_scale*left.get(x,0)-right_scale*right.get(x,0))**2
               for x in left.keys()|right.keys())


def test_samples(sites, k, totals):
    n=len(sites)
    true=histogram(sites,sites)
    norm_numerator=sum(v*v for v in true.values())
    classes=defaultdict(dict)
    err_total=0
    for centers in product(sorted(sites),repeat=k):
        start=centers[0]
        offsets=tuple(c-start for c in centers)
        hist=histogram(centers,sites)
        # This equals (kn)^2 times ||Fhat-F||_2^2 on all of Z.
        err=squared_distance(hist,true,n,k)
        classes[offsets][start]=(hist,err)
        err_total+=err

    mean=Fraction(err_total, n**k*(k*n)**2)
    target=(n-Fraction(norm_numerator,n**2))/k
    assert mean==target
    good_count=0
    pair_dist={}
    for offsets, group in classes.items():
        # Compute class membership once by intersecting shifts of the cap.
        expected={t for t in sites if all(t+c in sites for c in offsets)}
        assert expected==group.keys()
        for t,u in combinations(sorted(group),2):
            ht,et=group[t]
            hu,eu=group[u]
            step=2*(u-t)
            assert shifted(ht,step)==hu
            # Same identity using samples of *doubled* centers: shift is then step.
            doubled=tuple(2*(t+c)+step for c in offsets)
            assert Counter(z-x for z in doubled for x in sites)==hu
            if step not in pair_dist:
                pair_dist[step]=squared_distance(true,shifted(true,step))
            assert k*k*pair_dist[step] <= 2*(et+eu)
            totals["same-class pairs"]+=1
            if et<=2*target*(k*n)**2 and eu<=2*target*(k*n)**2:
                # Two good translated empirical models give an almost period.
                assert Fraction(pair_dist[step],n*n)<=8*target
                good_count+=1
    totals["two-good pairs"]+=good_count
    totals["sample classes"]+=len(classes)
    totals["sample tuples"]+=n**k
    return mean


def test_smoothing(sites, P):
    """(F*mu_P)(b)=mean_p F(b-p); g(x)=mean_p 1_A(x+p)."""
    n=len(sites)
    Fnum=histogram(sites,sites)
    left=Fraction(sum(Fnum[b-p] for b,p in product(sites,P)),n*len(P))
    # Independently build all of g's support, then enumerate (b,c).
    gnum=Counter(a-p for a,p in product(sites,P))
    right=Fraction(sum(gnum[2*c-b] for b,c in product(sites,repeat=2)),n*len(P))
    assert left==right
    return left


def test_ambient(sites,N):
    n=len(sites)
    cnt=sum(0<=2*c-b<N for b,c in product(sites,repeat=2))
    first=sum(2*c<=N-1 for c in sites)
    other=n-first
    assert 2*cnt>= first*(first+1)+other*(other+1)
    assert 4*cnt>=n*n
    # Zero-shift cap intersections are exactly the diagonal pairs.
    assert sum(2*c-b in sites for b,c in product(sites,repeat=2))==n
    return cnt


def main():
    totals=Counter()
    witness=None
    min_ratio=None
    for N in (8,9,10):
        for mask in range(1,1<<N):
            sites={j for j in range(N) if mask>>j&1}
            if not is_cap(sites):
                continue
            totals["nonempty caps"]+=1
            n=len(sites)
            ambient=test_ambient(sites,N)
            ratio=Fraction(ambient,n*n)
            min_ratio=ratio if min_ratio is None else min(min_ratio,ratio)
            means=[test_samples(sites,k,totals) for k in (2,3)]
            # Includes an asymmetric packet: a sign error is not absorbed by symmetry.
            packets=[(0,),(-2,0,1),(1,4),(-2,0,2),tuple(sorted(sites))]
            smooth=[test_smoothing(sites,P) for P in packets]
            totals["smoothing tests"]+=len(packets)
            if N==10 and sites=={0,1,3,4,9}:
                witness=(means,smooth,ambient,n*n)
    assert witness is not None
    print('All integer caps in each of [0,8), [0,9), [0,10):',dict(totals))
    print('Minimum observed fraction reflected into the ambient interval:',min_ratio)
    print('A={0,1,3,4,9}, N=10: expected squared errors for k=2,3:',
          ', '.join(str(x) for x in witness[0]))
    print('Smoothing sums for P={0}, {-2,0,1}, {1,4}, {-2,0,2}, A:',
          ', '.join(str(x) for x in witness[1]))
    print(f'Reflections inside the interval in this example: {witness[2]} of {witness[3]}')


if __name__=='__main__':
    main()
