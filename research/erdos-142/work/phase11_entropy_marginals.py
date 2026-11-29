"""Exact examples of matched digit marginals and unequal progression structure.

Run with standard Python 3. The checker enumerates the integer progressions
after mixed-radix encoding, with no assumptions on carries or on their steps.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def binary_ternary(i):
    out,place=0,1
    while i:
        i,bit=divmod(i,2)
        out+=place*bit
        place*=3
    return out


def progression_count(values):
    chosen=set(values)
    seq=sorted(chosen)
    return sum(2*mid-low in chosen for j,mid in enumerate(seq) for low in seq[:j])


def interval_capacity(n):
    for k in range(n,0,-1):
        for subset in combinations(range(n),k):
            if progression_count(subset)==0:
                return k,subset
    raise AssertionError


def check(d,q,seed,repeat=1):
    s=len(seed)
    assert 2*max(seed)<q and len(set(seed))==s and progression_count(seed)==0 and q%s==0
    # The last protected digit has several copies of each label in one test.
    supports=[tuple(binary_ternary(j) for j in range(q*(repeat if i==d-1 else 1)))
              for i in range(d)]
    assert all(progression_count(x)==0 for x in supports)
    a,b=[],[]
    for inds in product(*(range(len(x)) for x in supports)):
        protected=tuple(x[j] for x,j in zip(supports,inds))
        phase=sum(inds)%q
        a.extend(((phase+y)%q,)+protected for y in seed)
        b.extend((y,)+protected for y in range(s*(phase//s),s*(phase//s+1)))
    assert len(a)==len(set(a))==len(b)==len(set(b))
    digit_sizes=[q]+list(map(len,supports))
    for missing in range(d+1):
        def marginal(points):
            return Counter(p[:missing]+p[missing+1:] for p in points)
        ha,hb=marginal(a),marginal(b)
        assert ha==hb
        expected=1
        for j,size in enumerate(digit_sizes):
            if j!=missing:
                expected*=size
        assert len(ha)==expected and set(ha.values())=={len(a)//expected}

    # The omitted highest digit requires no radix; it ranges over its support.
    steps=[1]
    for m in [q]+[max(x)+1 for x in supports[:-1]]:
        steps.append(steps[-1]*(2*m-1))
    def encoded(row):
        return sum(t*v for t,v in zip(steps,row))
    by_a=set(map(encoded,a)); by_b=set(map(encoded,b))
    assert len(by_a)==len(a) and len(by_b)==len(b)
    assert progression_count(by_a)==0
    columns=len(b)//s
    assert progression_count(by_b)==columns*progression_count(range(s))
    retained,witness=interval_capacity(s)
    witness_set={encoded(row) for row in b if row[0]%s in witness}
    assert len(witness_set)==columns*retained and progression_count(witness_set)==0
    print(f'd={d}, q={q}, s={s}: size {len(a)}, integer progressions in B: '
          f'{columns*progression_count(range(s))}, largest 3AP-free size in B: '
          f'{len(witness_set)} ({F(retained,s)} of B)')


if __name__=='__main__':
    assert __debug__
    check(2,9,(0,1,3),2)
    check(3,9,(0,1,3))
    check(2,16,(0,1,3,4))
