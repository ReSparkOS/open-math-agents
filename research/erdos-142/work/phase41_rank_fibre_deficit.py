"""Exact fibre and translated-quotient refinements for occupied rounded midpoints."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations


def cap(U):
    return all(2*y-x not in U for x in U for y in U if x<y)


def local(B):
    caps = []
    for mask in range(1,1<<B):
        v=frozenset(i for i in range(B) if mask>>i&1)
        if cap(v):
            caps.append(v)
    cases=0
    max_balanced=defaultdict(int)
    for ix,X in enumerate(caps):
        for Z in caps[ix:]:
            sums=Counter(x+z for x in X for z in Z)
            zeros={s//2 for s in sums if s%2==0}
            good={s//2:w for s,w in sums.items() if s%2 and s-1 not in sums}
            for Y in caps:
                if zeros & Y:
                    continue
                l=sum(good.get(y,0) for y in Y)
                assert l==sum(sums.get(2*y+1,0) for y in Y)
                a,b,c=sorted(map(len,(X,Y,Z)))
                H=a*b
                assert l*H <= c*H + 2*a*c*(H-l)
                if a==c:
                    max_balanced[a]=max(max_balanced[a],l)
                cases+=1
    print(f"width {B}: {cases} zero-free triples (endpoint swap removed); balanced maxima",
          sorted(max_balanced.items()))


def global_test():
    tested=0
    for mask in range(1,1<<12):
        A=tuple(i for i in range(12) if mask>>i&1)
        if not cap(A):
            continue
        for B in (2,3,4):
            for t in range(B):
                bins=defaultdict(set)
                for x in A:
                    h,a=divmod(x+t,B)
                    bins[h].add(a)
                p=h=l=btotal=0
                for i,j,k in combinations(bins,3):
                    if i+k!=2*j:
                        continue
                    X,Y,Z=bins[i],bins[j],bins[k]
                    a,b,c=sorted(map(len,(X,Y,Z)))
                    rows=sum(x+z==2*y+1 for x in X for z in Z for y in Y)
                    assert not any(x+z==2*y for x in X for z in Z for y in Y)
                    p+=a*c
                    h+=a*b
                    l+=rows
                    btotal+=b
                assert l*l<=p*(btotal+2*(h-l))
                assert 2*p<=3*len(A)**2
                tested+=1
    print(tested,"translated quotients of all nonempty caps in [0,12): both aggregate inequalities")


def sharp(n):
    U={4**i for i in range(n)}
    V={4**(i+n) for i in range(n)}
    X={2*x for x in U}
    Z={2*z+1 for z in V}
    Y={x+z for x in U for z in V}
    B=1+2*max(X|Y|Z)
    S=X|{3*B+y for y in Y}|{6*B+z for z in Z}
    assert cap(S) and len(Y)==n*n
    assert sum(x+z==2*y+1 for x in X for z in Z for y in Y)==n*n
    print(f"full local incidence: sizes ({n},{n},{n*n}), all {n*n} rows in an actual cap")


if __name__=="__main__":
    for B in (5,6,7):
        local(B)
    global_test()
    sharp(3)
    sharp(5)
