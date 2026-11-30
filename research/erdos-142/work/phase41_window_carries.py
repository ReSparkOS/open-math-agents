"""Exact carry words in translated nested interval partitions."""

from collections import Counter
from fractions import Fraction
from math import comb


def word(d, u, q, k):
    x, z = u-d, u+d+1
    return tuple((x//b + z//b == 2*(u//b)) for j in range(k+1) for b in [q<<j])


def bin_tail(n, r):
    return Fraction(sum(comb(n,i) for i in range(min(n+1,r))), 2**n)


def check_nested(q, k):
    width = q << k
    histogram = Counter()
    equality = 0
    for d in range(width):
        words = [word(d,u,q,k) for u in range(width)]
        histogram.update(words)
        counts = Counter(sum(w[1:]) for w in words)
        for r in range(1,k+1):
            observed = Fraction(sum(v for j,v in counts.items() if j<r),width)
            limit = bin_tail(k-r,r)
            assert observed <= limit
        a = (2*d+1)//q
        allowed = sum(((a>>j) ^ (a>>(j+1))) & 1 == 0 for j in range(k))
        true_adjacent = sum(any(w[j] and w[j+1] for w in words) for j in range(k))
        assert allowed == true_adjacent
        if allowed == 0:
            equality += 1
            conditioned = [sum(w[1:]) for w in words if w[0]]
            for r in range(1,k+1):
                observed = Fraction(sum(z<r for z in conditioned),len(conditioned))
                assert observed == bin_tail(k-r,r)
    assert equality == q
    assert len(histogram) == 2**(k+1) and len(set(histogram.values())) == 1
    return width*width


def check_blocks():
    q, r, k = 2, 2, 2
    depth = (r+2)*k
    width = q << depth
    profiles = Counter()
    checks = 0
    for d in range(width):
        a = (2*d+1)//q
        good = []
        for i in range(k):
            j = 2+i*(r+2)
            sub = (a>>(j-1)) % (1<<(r+2))
            if sub in (0, (1<<(r+2))-1):
                good.append(j)
        profiles[len(good)] += 1
        for j in good:
            for low in range(q<<(j-2)):
                hits = 0
                for b in range(4):
                    u = low + (q<<(j-2))*b
                    w = word(d,u,q,depth)
                    hits += all(w[j:j+r+1])
                assert hits >= 2
                checks += 1
    for h, n in profiles.items():
        assert Fraction(n,width) == comb(k,h)*Fraction(1,8)**h*Fraction(7,8)**(k-h)
    return checks


def cap(a):
    return all(2*y-x not in a for x in a for y in a if x!=y)


def rounded(a):
    return [(x,(x+z-1)//2,z) for x in a for z in a
            if x<z and (x+z)%2 and (x+z-1)//2 in a]


def encode(a, middle_shift):
    union = ({33*x for x in a} | {33*(y+middle_shift)+4 for y in a} |
             {33*(z-1+2*middle_shift)+9 for z in a})
    expected = {(33*x,33*(y+middle_shift)+4,33*(z-1+2*middle_shift)+9)
                for x,y,z in rounded(a) for x,z in [(x,z),(z,x)]}
    assert cap(union) and len(union)==3*len(a) and set(rounded(union))==expected
    return expected


def check_encoding():
    a = {0,4,6,7,9,13,15,27}
    assert cap(a)
    q,k = 2,5
    width = q<<k
    totals = Counter()
    for shift in range(width):
        rows = encode(a,2*(max(a)+1)+width+shift)
        for x,y,_ in rows:
            for t in range(width):
                totals[word(y-x,y+t,q,k)] += 1
    assert len(totals)==2**(k+1) and len(set(totals.values()))==1
    fine = 1<<16
    L = round(Fraction((14*width//2)*fine-27, 6*33))
    marked = encode(a,L)
    for x,y,_ in marked:
        gap = 2*(y-x)+1
        for j in range(k):
            b = fine<<j
            rounded_gap = (gap+b)//(2*b)
            assert rounded_gap%2
    return len(marked), min(totals.values()), len(totals)


if __name__ == "__main__":
    total = sum(check_nested(q,k) for q,k in [(2,1),(4,2),(6,3),(2,5),(2,7)])
    print(f"literal nested quotient paths checked={total}")
    print(f"conditional four-extension tests with consecutive exact runs={check_blocks()}")
    marked, per, patterns = check_encoding()
    print(f"encoded cap: rounded rows={marked}; all {patterns} carry words occur {per} times each across shared shifts")
    print("three-chart alternating-gap example: all rows forbid adjacent exact levels")
