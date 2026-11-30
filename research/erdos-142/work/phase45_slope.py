"""Independent finite checks of the modular-curve bounds and the parallel-line escape."""
from itertools import combinations, permutations, product
from random import Random
from fractions import Fraction
from collections import defaultdict


def curve_tests():
    checks=0
    for p in (7,11,17,23):
        plane=list(product(range(p),repeat=2))
        # The rectangular hyperbola has precisely the origin as a possible
        # reflection center. This is the shifted center, not the middle M.
        for kind,C in [("hyperbola",{(x,y) for x,y in plane if x*y%p==1}),
                       ("parabola",{(x,x*x%p) for x in range(p)})]:
            for sx,sy in plane:
                hits=sum(((sx-x)%p,(sy-y)%p) in C for x,y in C)
                if kind=="hyperbola" and (sx,sy)==(0,0):
                    assert hits==len(C)
                else:
                    assert hits<=4
                checks+=1
        # Two nonparallel lines and two incompatible parallel lines.
        for lines in [[(0,0),(1,0)],[(2,0),(2,2)]]:
            if any(a==b==c and (v+w-2*u-1)%p==0
                   for (a,v),(b,u),(c,w) in product(lines,repeat=3)):
                continue
            C={(x,(s*x+b)%p) for s,b in lines for x in range(p)}
            H={(x,y) for x,y in C if any(s==t and (2*(y-s*x)+1-b-c)%p==0
                                         for (s,b),(t,c) in product(lines,repeat=2))}
            assert len(H)<=len(lines)**3
            for j,y in C-H:
                hits=sum(((2*j-x)%p,(2*y+1-v)%p) in C for x,v in C)
                assert hits<=len(lines)**2
                checks+=1
    print(f"exact reflection counts on nonlinear and line-union curves: {checks}")


def polynomial_product():
    q=5*7
    m=4*q+3
    rng=Random(45142)
    data=[j*(j-1)//2+q*rng.randrange(3) for j in range(m)]
    allowed={d for d in range(q) if d*d%q==1}
    assert len(allowed)==4
    units=0
    for j in range(m):
        for d in range(1,min(j,m-1-j)+1):
            t=data[j-d]+data[j+d]-2*data[j]
            assert t!=0
            if t==1:
                assert d%q in allowed
                units+=1
    assert 0<units<=m*((m+q-1)//q)*len(allowed)
    print(f"mod 5 and 7: {m} sites, {units} unit rows, all in the four step residues {sorted(allowed)}")


def is_cap(A):
    return all((u+v)%2 or (u+v)//2 not in A for u,v in combinations(A,2))


def parallel_escape():
    X,Y,Z=(0,1,3,4),(0,1,4,5),(1,4,5,8)
    n=len(X)
    actual=[(x,y,z) for x,y,z in product(X,Y,Z) if x+y==z]
    assert len(actual)==10 and all(is_cap(s) for s in (X,Y,Z))
    best,fixture=0,None
    for x,y,z in product(permutations(X),permutations(Y),permutations(Z)):
        counts=([t for t in actual if x.index(t[0])+y.index(t[1])-z.index(t[2])==r]
                for r in (0,n))
        for r,rows in zip((0,n),counts):
            if len(rows)>best:
                best,fixture=len(rows),(x,y,z,r,rows)
    x,y,z,r,rows=fixture
    q=7*11
    aux=13
    B=q*aux
    left=next(v for v in range(B) if v%7==3 and v%11==8 and v%aux==0)
    mid=next(v for v in range(B) if v%7==3 and v%11==2 and v%aux==1)
    right=2*mid-left+1
    assert (right%7,right%11,right%aux)==(4,8,3)
    data=[None]*(12*n)
    for k in range(n):
        data[2*k]=2*B*x[k]+left
        data[5*n+k]=B*z[k]+mid
        data[10*n+2*k-2*r]=2*B*y[k]+right
    values={v for v in data if v is not None}
    assert len(values)==3*n and is_cap(values)
    next_value=left+q*(max(values)//q+2)
    for j,v in enumerate(data):
        if v is None:
            while next_value in values or not is_cap(values|{next_value}):
                next_value+=q
            data[j]=next_value
            values.add(next_value)
            next_value+=q
    assert is_cap(values) and len(values)==len(data)
    slope=next(a for a in range(q) if a%7==2 and a%11==4)
    F=[v+j*slope for j,v in enumerate(data)]
    assert all((v-2*j)%7 in (3,4) and (v-4*j)%11 in (2,8) for j,v in enumerate(F))
    good=set()
    for j in range(len(F)):
        for d in range(1,min(j,len(F)-j-1)+1):
            defect=F[j-d]+F[j+d]-2*F[j]
            assert defect!=0
            if defect==1:
                good.add((j-d,j,j+d))
    prescribed={(2*x.index(a),5*n+z.index(c),10*n+2*y.index(b)-2*r) for a,b,c in rows}
    assert prescribed<=good and len(prescribed)==best
    print(f"two-line escape: all {len(F)} sites obey two prescribed lines at BOTH primes; "
          f"{len(good)} genuine unit rows, {best} designated rows, no zero second differences")


def strip_test():
    rng=Random(14542)
    slopes=list(map(Fraction,("0","1/5","4/3","-1/2")))
    intercepts=[0,-3,2,4]
    w=Fraction(1,2)
    delta=Fraction(1,3)
    wide=narrow=0
    for _ in range(64):
        n=72
        roles=[rng.randrange(len(slopes)) for _ in range(n)]
        data=[round(i*slopes[r]+intercepts[r]) for i,r in enumerate(roles)]
        groups=defaultdict(list)
        local=0
        for j in range(n):
            for d in range(1,min(j,n-1-j)+1):
                idx=(j-d,j,j+d)
                if data[j-d]+data[j+d]-2*data[j]!=1:
                    continue
                p,q,r=(roles[t] for t in idx)
                if max(slopes[s] for s in (p,q,r))-min(slopes[s] for s in (p,q,r))<delta:
                    assert abs(intercepts[p]+intercepts[r]-2*intercepts[q]-1)<=4*w+2*n*delta
                    local+=1
                else:
                    for a,b in combinations(range(3),2):
                        if abs(slopes[roles[idx[a]]]-slopes[roles[idx[b]]])>=delta:
                            k=3-a-b
                            groups[k,idx[k],roles[idx[a]],roles[idx[b]]].append(d)
                            break
        for (k,*_),steps in groups.items():
            assert max(steps)-min(steps)<=(4 if k==1 else 3)*w/delta
        M=max(sum(t<=slopes[s]<=t+2*delta for s in roles) for t in slopes)
        assert 2*local<=n*M
        narrow+=local
        wide+=sum(len(g) for g in groups.values())
    assert wide and narrow
    print(f"64 noncontiguous real-strip assignments: {wide} separated-slope and {narrow} clustered-slope rows checked")


if __name__=="__main__":
    curve_tests()
    polynomial_product()
    parallel_escape()
    strip_test()
