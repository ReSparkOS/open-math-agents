"""Replay the three seam exchanges on grids through the same physical points.

For the continuum statement use r=3. Any insertion within torus sup distance
1/144 of either proposed addition is obstructed if deletions from the published
set are confined to the radius-1/144 square around that exchange's donor.
If the exterior is fixed almost everywhere, this conclusion holds almost
everywhere in the insertion square. Additional insertions anywhere are allowed.
"""
from fractions import Fraction as F
from itertools import product
from phase3_orbit_splice_referee import feasible


OFFSET=(F(1,168),F(1,132))
RADIUS=F(1,144)


def physical(p,q):
    return tuple((F(i,q)+d)%1 for i,d in zip(p,OFFSET))


def published(p,q):
    x,y=physical(p,q)
    s=x+y
    e=F(1,10000)
    return (x>F(1,2) and F(2,3)<s<F(7,6)
            or x>F(1,2)>y and F(7,6)+e<s<F(17,12)
            or x<F(1,2)<y and F(7,6)+e<s<F(17,12) and x+s>F(3,2)+e)


def closed_interval_core(q,k):
    # On the cyclic line, every displayed point has a genuine midpoint row.
    m=q//2
    assert 3<=k<=m-3
    rows={t:(t-1,t+1) for t in range(m+2,q-1)}
    rows[k]=(m+k-1,m+k+1)
    rows[m+1]=(k,(2*(m+1)-k)%q)
    rows[q-1]=(k,q-2-k)
    core={k}|set(range(m+1,q))
    assert set(rows)==core
    for t,(a,b) in rows.items():
        assert a in core and b in core and a!=b and (a+b-2*t)%q==0
    return rows


def continuum(q,level,k,j):
    assert q==72
    rows=closed_interval_core(q,k)
    donor_x=F(1,2)+OFFSET[0]
    p=lambda t:(t,(level-t)%q)
    c=(F(1+j,24)+sum(OFFSET))%1
    assert 2*RADIUS<c<F(1,6)-2*RADIUS
    for t in rows:
        if t==k:continue
        x,y=physical(p(t),q)
        assert (x+y)%1==c
        assert F(1,2)+RADIUS<x<1-RADIUS
        d=abs(x-donor_x)
        assert min(d,1-d)>=2*RADIUS
        # After any sup-norm shift smaller than RADIUS, first coordinate
        # remains above 1/2 and the diagonal remains in (0,1/6). Therefore
        # the shifted representative has sum 1+c' in (1,7/6), in the first
        # EHPS polygon regardless of trimming. It remains outside the donor
        # square since even its first-coordinate distance exceeds RADIUS.
    return len(rows)


def main():
    for r in (1,2,3,4):
        q=24*r
        # Positive results use direct endpoint-pair peeling on the entire plane
        # sample. Negative results need only the much smaller line certificate.
        S=(frozenset(p for p in product(range(q),repeat=2) if published(p,q))
           if r<=2 else None)
        for j in (0,1,2):
            level=r*(1+j)
            p=lambda t:(t,(level-t)%q)
            donor=p(q//2)
            assert donor==(12*r,(13+j)*r)
            result=[]
            for additions in ((r,),(2*r,),(r,2*r)):
                if max(additions)<3:
                    assert donor in S and not (set(map(p,additions))&S)
                    passed=feasible(q,(S-{donor})|set(map(p,additions)))
                    assert passed
                else:
                    k=max(additions)
                    rows=closed_interval_core(q,k)
                    assert all(p(t)!=donor and published(p(t),q) for t in rows if t!=k)
                    assert all(not published(p(t),q) for t in additions)
                    for t,(a,b) in rows.items():
                        assert all((x+z-2*y)%q==0 for x,y,z in zip(p(a),p(t),p(b)))
                    if r==3:
                        for k in additions:assert continuum(q,level,k,j)==36
                    passed=False
                result.append(passed)
            assert result=={1:[True,True,True],2:[True,False,False],
                            3:[False]*3,4:[False]*3}[r]
            print('order',q,'exchange',j,'first, second, both',result)
    print('Six insertion squares excluded for open sup-radius',RADIUS)


if __name__=='__main__':
    main()
