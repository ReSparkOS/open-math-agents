"""Exact checks of local capacities, rectangular soundness and ternary line lifting."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def is_cap(A):
    return all(2*y-x not in A for x in A for y in A if x<y)


def subsets(A):
    return [s for r in range(len(A)+1) for s in combinations(A,r)]


def digits(q,c,d):
    return [(x,y,x+y+c-q*d) for x,y in product(range(q),repeat=2)
            if 0<=x+y+c-q*d<q]


def matrix(q):
    caps=[set(A) for A in subsets(range(q)) if is_cap(A)]
    matrix={}
    for c,d in product(range(2),repeat=2):
        S=digits(q,c,d)
        matrix[c,d]=max(sum(x in X and y in Y and z in Z for x,y,z in S)
                        for X,Y,Z in product(caps,repeat=3))
    assert matrix[0,0]==matrix[1,1] and matrix[0,1]==matrix[1,0]
    return matrix


def charts(S):
    # Return a single ordered triple of symbols for each obstructed projection.
    out={}
    for i in range(3):
        known={v[i]:v for v in S}
        for a,b in combinations(sorted(known),2):
            c=2*b-a
            if c in known:
                out[i]=(known[a],known[b],known[c])
                break
    return out


def pack(a,b):
    return tuple(x+3*y for x,y in zip(a,b))


def verify_small(M):
    globals_=[set(S) for S in ((0,1,3,4),(0,1,4,6),(1,3,6,8),(1,2,4,5))]
    assert all(is_cap(S) for S in globals_)
    tested=lifts=0
    for c in range(2):
        layers=[digits(3,0,c),digits(3,c,0)]
        for A,B in product(*[[x for x in subsets(S) if x] for S in layers]):
            hats=[charts(A) if len(A)>M[0,c] else {}, charts(B) if len(B)>M[c,0] else {}]
            assert len(A)<=M[0,c] or hats[0]
            assert len(B)<=M[c,0] or hats[1]
            rows=[pack(a,b) for a,b in product(A,B)]
            assert all(x+y==z for x,y,z in rows)
            for i in hats[0].keys() & hats[1].keys():
                for inc,jump in product((-1,0,1),repeat=2):
                    if (inc,jump)==(0,0):
                        continue
                    vals=[pack(hats[0][i][1+t*inc],hats[1][i][1+t*jump])[i] for t in (-1,0,1)]
                    assert vals[0]!=vals[2] and vals[0]+vals[2]==2*vals[1]
                    lifts+=1
            best=F(1)
            for i in range(3):
                fail=(1-F(3,len(A)) if i in hats[0] else 1)*(1-F(3,len(B)) if i in hats[1] else 1)
                best=min(best,fail+(1-fail)*F(2,3))
            for U,V,W in zip(globals_,globals_[1:]+globals_[:1],globals_[2:]+globals_[:2]):
                good=sum(x in U and y in V and z in W for x,y,z in rows)
                assert F(good,len(rows))<=best
                tested+=1
    return tested,lifts


def tail(n,p):
    return sum(comb(n,i)*p**i*(1-p)**(n-i) for i in range(6))


def check_weighted_products():
    symbols = digits(3,0,0)
    distinguished = charts(symbols)[0]
    caps = [set(s) for s in subsets(range(9)) if len(s) == 4 and is_cap(s)]
    count = 0
    for seed in range(1,13):
        masses = []
        flags = []
        for pos in range(2):
            weights = [1 + ((i+1)*(seed+pos+1) + i**2 + seed*pos) % 11
                       for i in range(len(symbols))]
            law = {a:F(w,sum(weights)) for a,w in zip(symbols,weights)}
            masses.append(law)
            flags.append(3*min(law[a] for a in distinguished))
        neither = (1-flags[0])*(1-flags[1])
        bound = neither+(1-neither)*F(2,3)
        for i,U in enumerate(caps):
            V,W = caps[(i+1)%len(caps)],caps[(3*i+2)%len(caps)]
            genuine = F(0)
            for a,b in product(symbols,repeat=2):
                x,y,z=pack(a,b)
                if x in U and y in V and z in W:
                    genuine += masses[0][a]*masses[1][b]
            assert genuine <= bound
            count += 1
    return count


if __name__=="__main__":
    for q in (3,4,5):
        M=matrix(q)
        print("q",q,"local maximum matrix",[[M[c,d] for d in range(2)] for c in range(2)])
        if q==3:
            print("rectangles with fixed global caps tested, oriented line checks:",*verify_small(M))
            print("nonuniform digit-product laws with specified caps checked:",check_weighted_products())
        p=F(6,q*(q+1))
        h=next(n for n in range(6,1000) if tail(n,p)<F(23,752))
        assert tail(h-1,p)>=F(23,752)
        print("at precision 1/2, at most",3*h-3,"oversized digits by the six-dimensional bound")
