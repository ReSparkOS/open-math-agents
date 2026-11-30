"""Exact small checks for carryless ternary shifts of ordinary integer caps."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def digits(x,n):
    return tuple((x//3**i)%3 for i in range(n))


def number(x):
    return sum(d*3**i for i,d in enumerate(x))


def make_tables(n):
    vs=[digits(x,n) for x in range(3**n)]
    plus=[[number([(a+b)%3 for a,b in zip(x,y)]) for y in vs] for x in vs]
    neg=[number([(-a)%3 for a in x]) for x in vs]
    third=[[neg[plus[a][b]] for b in range(3**n)] for a in range(3**n)]
    return vs,plus,neg,third


def field_capacity(n):
    if n==0:
        return 1
    vs,_,_,third=make_tables(n)
    count=len(vs)
    best=1
    def visit(chosen,available):
        nonlocal best
        best=max(best,len(chosen))
        while len(chosen)+available.bit_count()>best:
            bit=available & -available
            x=bit.bit_length()-1
            available ^= bit
            after=available
            for y in chosen:
                after &= ~(1<<third[x][y])
            visit(chosen+[x],after)
    # Every maximum nonempty field cap has a translate through zero.
    visit([0],(1<<count)-2)
    return best


def progression_packing(sites):
    ordered=sorted(sites)
    bits={x:1<<i for i,x in enumerate(ordered)}
    rows=[bits[a]|bits[b]|bits[(a+b)//2] for a,b in combinations(ordered,2)
          if (a+b)%2==0 and (a+b)//2 in bits]
    by_first=[[row for row in rows if row&(1<<i)] for i in range(len(ordered))]
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        bit=mask & -mask
        return max([solve(mask^bit)]+
                   [1+solve(mask^r) for r in by_first[bit.bit_length()-1] if r&mask==r])
    return solve((1<<len(ordered))-1)


def project(x,axes):
    return tuple(x[i] for i in axes)


def digit_profile(points,vs,plus,neg,axes):
    return Counter(project(vs[plus[x][neg[y]]],axes) for x in points for y in points)


def verify_family(n,sites,caps):
    vs,plus,neg,_=make_tables(n)
    all_t=range(len(vs))
    sets=[frozenset(plus[t][x] for x in sites) for t in all_t]
    pack=[progression_packing(s) for s in sets]
    for k in range(1,n+1):
        threshold=Fraction(len(sites)-3**(n-k)*caps[k],3**k)
        if threshold<=0:
            continue
        bad={t for t in all_t if pack[t]<threshold}
        assert len(bad)<=sum(comb(n,i)*2**(n-i) for i in range(k))
        for axes in combinations(range(n),k):
            assert len({project(vs[t],axes) for t in bad})<3**k
    if pack[0]==0 and sites:
        h=sum(s==sets[0] for s in sets)
        d=next(i for i in range(n+1) if 3**i==h)
        assert 2*d<=n and len(sites)*3**d<=3**n*caps[d]
    return pack


def main():
    caps=[field_capacity(n) for n in range(4)]
    assert caps==[1,2,4,9]
    print("Exact vector-space capacities in dimensions 0..3:", caps)
    for mask in range(1<<9):
        verify_family(2,{a for a in range(9) if mask>>a&1},caps)
    print("All 512 two-digit ordinary sets, all nine carryless translates, "
          "and every prescribed subset of positions passed.")
    sites={0,2,3,7,8,10,15,19,21,24,26}
    pack=verify_family(3,sites,caps)
    vs,plus,neg,third=make_tables(3)
    axes=[j for k in range(4) for j in combinations(range(3),k)]
    reference={j:digit_profile(sites,vs,plus,neg,j) for j in axes}
    for t in range(27):
        shifted={plus[t][x] for x in sites}
        for j in axes:
            assert digit_profile(shifted,vs,plus,neg,j)==reference[j]
    for a,b in combinations(range(27),2):
        c=third[a][b]
        if b>=c:
            continue
        h=sum(vs[a][j]!=vs[b][j] for j in range(3))
        good=0
        for t in range(27):
            translated=[vs[plus[t][x]] for x in (a,b,c)]
            if any(all(triple[j]==1 or triple[0]==triple[1]==triple[2]
                       for triple in zip(*translated)) for j in range(3)):
                good+=1
        assert good==3**(4-h)
    print("Three-digit, 11-point ordinary cap; all eight projected difference "
          "multisets invariant under each translation. Maximum disjoint "
          "ordinary progression counts:", sorted(Counter(pack).items()))
    for d in range(1,5):
        sharp={sum(x*9**i for i,x in enumerate(word)) for word in product((0,5,7),repeat=d)}
        assert all(2*a-b not in sharp for a,b in combinations(sharp,2))
        assert all(2*b-a not in sharp for a,b in combinations(sharp,2))
        for step in (5*9**i for i in range(d)):
            assert {number([(a+b)%3 for a,b in zip(digits(x,2*d),digits(step,2*d))])
                    for x in sharp}==sharp
    print("Sharp stabilizer examples checked through eight ternary digits (81 sites).")
    x=Fraction(3,5)
    assert Fraction(69,25)**3*x*x-(1+x+x*x)**3==Fraction(15356,390625)


if __name__=='__main__':
    main()
