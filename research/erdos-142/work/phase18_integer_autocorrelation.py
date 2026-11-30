"""Exact checks of integer difference counts, sumsets, and tensor midpoint separation."""

from collections import Counter
from itertools import combinations, product


def differences(a):
    return Counter(x-y for x in a for y in a)


def proper_rows(a):
    return {(x,(x+z)//2,z) for x,z in combinations(sorted(a),2)
            if (x+z)%2==0 and (x+z)//2 in a}


def sumset(a,b):
    return {x+y for x in a for y in b}


def check_diameter():
    # After translation, every non-singleton of diameter d contains 0 and d.
    # The histogram of positive distances plus the size determines the full correlation.
    total = 0
    for d in range(1,14):
        groups = {}
        for mask in range(1<<(d-1)):
            points = {0,d}|{i for i in range(1,d) if mask>>(i-1)&1}
            counts = differences(points)
            signature = tuple(counts[h] for h in range(d+1))
            groups[signature] = groups.get(signature,0) | (2 if proper_rows(points) else 1)
            total += 1
        assert any(flag==3 for flag in groups.values()) == (d==13)
    p, q = {0,1,4,5,11,13}, {0,3,7,11,12,13}
    assert differences(p)==differences(q) and not proper_rows(p)
    assert proper_rows(q)=={(3,7,11),(11,12,13)}
    print(f"minimum_diameter=13 normalized_subsets_checked={total} six_site_proper_rows=0,2")


if __name__ == "__main__":
    check_diameter()
    x, y = {0,1,3},{0,7,19}
    p = sumset(x,{19-v for v in y})
    q = sumset(x,y)
    assert len(p)==len(q)==9
    assert differences(p)==differences(q) and not proper_rows(p)
    assert proper_rows(q)=={(0,10,20),(1,10,19)}
    sp,sq={0},{0}
    for j in range(1,11):
        sp,sq = sumset(sp,p),sumset(sq,q)
        assert len(sp)==len(sq)
        if j<5:
            assert len(sp)==(9,35,63,87)[j-1]
        else:
            assert sp==sq==set(range(22*j+1))-{22*j-1}
        if j<=5:
            print(f"j={j} size={len(sp)} equal_support={sp==sq}")

    # Two low digits, plus a four-site AP-free upper block.
    t, c = 2, {0,1,3,4}
    assert not proper_rows(c)
    def words(alphabet):
        return {i+89*j+89**2*k for i,j,k in product(alphabet,alphabet,c)}
    a,b = words(p),words(q)
    assert len(a)==len(b)==len(c)*9**t and differences(a)==differences(b)
    assert not proper_rows(a) and 2*len(proper_rows(b))==(13**t-9**t)*len(c)
    sa,sb,sc = {0},{0},{0}
    for j in range(1,6):
        sc = sumset(sc,c)
        sa,sb = sumset(sa,a),sumset(sb,b)
        if j<5:
            assert len(sa)==len(sb)==len(sc)*(9,35,63,87)[j-1]**t
        else:
            assert sa==sb
    eligible = {0,10,20}
    packed = set()
    for k in c:
        for i,j in product(q,q):
            digit = 0 if i in eligible else 1 if j in eligible else None
            if digit is None or (i,j)[digit]!=0:
                continue
            row = {v+89*j+89**2*k if digit==0 else i+89*v+89**2*k for v in eligible}
            assert len(row)==3 and row<=b and not row & packed and len(proper_rows(row))==1
            packed |= row
    assert len(packed)==len(c)*(9**t-6**t)
    print(f"two_digits high_block={len(c)} size={len(a)} "
          f"proper_unordered_rows={len(proper_rows(a))},{len(proper_rows(b))} "
          f"disjoint_packed_triples={len(packed)//3}")
