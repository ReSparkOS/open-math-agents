"""Exact multi-site repair and integer-conflict counts; Python standard library."""
from fractions import Fraction
from itertools import combinations,product
from math import isqrt
from phase33_extremal_explore import masks


def cap(s):
    return all(x+z!=2*y for x,y,z in combinations(sorted(s),3))


def direct(n,a,r,p):
    retained=a-r
    pool={x for x in range(n) if x not in a and cap(retained|{x})}
    E={(x,y) for x,y in combinations(sorted(pool),2) if not cap(retained|{x,y})}
    triples={(x,y,z) for x,y,z in combinations(sorted(pool),3) if x+z==2*y}
    t=len(r);b=len(pool)
    if b>=t+1:
        assert all(not cap(retained|set(u)) for u in combinations(pool,t+1))
    if b>=2*t:
        z=Fraction(2*t,b)
        assert z*b-z*z*len(E)-z**3*len(triples)<=t
    assert len(triples)<=max(0,b-1)**2//4
    # Physical midpoint and endpoint completion counts in F_p.
    tm=sum(1 for x in pool for y in pool if (x+y)*((p+1)//2)%p in a)
    te=sum(1 for x in pool for y in pool if (2*y-x)%p in a)
    assert 2*len(E)<=tm+2*te
    # An exact lower bound for the true Fourier magnitude, by Parseval.
    # Verify (1) for r=1 and (2) for the entire pool with this smaller
    # right side whenever possible. These finite cases all meet it.
    M0=isqrt((p*len(a)*(n-len(a)))//(n*(p-1)))
    assert b*(n-6*len(a)*t)<=n*(2*t*t+6*t*M0)
    if t==1:
        assert len(E)==b*(b-1)//2
        assert b*(n-3*len(a))<=n*(1+3*M0)
    return b


def finite():
    size=0;tested=0;largest=0
    for n in range(1,23):
        rows,rec=masks(n)
        if next(rec(0,0,size+1),None) is not None:size+=1
        if n<4:continue
        maxima=[{x for x in range(n) if m>>x&1} for m in rec(0,0,size)]
        p=next(p for p in range(4*n,8*n) if all(p%j for j in range(2,isqrt(p)+1)))
        # Ties for largest sum all obey the orientation assertion simultaneously.
        w=max(map(sum,maxima))
        for a in [a for a in maxima if sum(a)==w]:
            for x in set(range(n))-a:
                ob=[(u,v) for u,v in combinations(sorted(a),2) if not cap({x,u,v})]
                assert len(ob)!=1 or x<min(ob[0])
        # Relatively slow brute force: two end cases from the independent enumeration.
        for a in (maxima[0],maxima[-1]):
            for s in (1,2,3):
                for r in combinations(a,s):
                    largest=max(largest,direct(n,a,set(r),p))
                    tested+=1
    print("Exact multi-site replays",tested,"largest released pool",largest,
          "all sum-maximizing maxima at N=4..22 pass the oriented single-witness test.")


def ternary():
    for d in range(2,10):
        H=(3**d-1)//2
        old={sum(e*3**i for i,e in enumerate(row)) for row in product((0,1),repeat=d)}
        def lower(h):
            u=v=0;power=1
            while h:
                h,j=divmod(h,3)
                u+=power*(j>0)
                v+=power*(j==1)
                power*=3
            return v,u
        for h in set(range(H+1))-old:
            v,u=lower(h)
            vp,up=lower(H-h)
            up,vp=H-up,H-vp
            assert {v,u,up,vp}<=old and v<u<h<up<vp
            assert h+v==2*u and h+vp==2*up
        print("ternary digits",d,"interval size",H+1,"old size",len(old),
              "holes with two disjoint opposite-side witnesses",H+1-len(old))


if __name__=='__main__':
    finite()
    ternary()
