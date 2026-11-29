"""Standalone verifier of the four-digit 18, its rational cut factors and its carry."""
from itertools import product


A = (0, 3, 7, 8, 18, 21, 25, 26, 37, 38, 54, 57, 61, 62, 72, 75, 79, 80)


def rational_factors(points, nr, nc):
    support = set(points)
    rows = {p//nc for p in support}
    cols = {p%nc for p in support}
    groups = {r: frozenset(c for c in cols if r*nc+c not in support) for r in rows}
    distinct = sorted(set(groups.values()), key=sorted)
    labels = {g: i+1 for i, g in enumerate(distinct)}
    assert all(E == F or E.isdisjoint(F) for E, F in product(distinct, repeat=2))
    row = [(1,labels[groups[r]]) if r in rows else (0,0) for r in range(nr)]
    col = []
    for c in range(nc):
        label = next((labels[g] for g in distinct if c in g), 0)
        col.append((-label,1) if c in cols else (0,0))
    assert all(((u[0]*v[0]+u[1]*v[1]) != 0) == (r*nc+c in support)
               for r,u in enumerate(row) for c,v in enumerate(col))
    return row, col


def first_ap(points):
    points = set(points)
    return next(((x,y,2*y-x) for x in sorted(points) for y in sorted(points)
                 if x < y and 2*y-x in points), None)


if __name__ == '__main__':
    assert len(set(A)) == 18 and all(0 <= a < 81 for a in A)
    assert first_ap(A) is None
    for k in (1,2,3):
        factors = rational_factors(A, 3**k, 3**(4-k))
        nc = 3**(4-k)
        types = {frozenset(p%nc for p in A if p//nc == r) for r in range(3**k)}
        types.discard(frozenset())
        U,V = types
        assert U.isdisjoint(V)
        print('cut',k,'verified integer factors:',factors)
    witness = first_ap([81*h+l for h,l in product(A,repeat=2)])
    assert witness is not None
    print('first progression in two copies:',witness)
    for t in (1,2,3):
        high = [sum(a*3**i for i,a in enumerate(d)) for d in product((0,2),repeat=t)]
        words = [81*h+a for h in high for a in A]
        assert len(set(words)) == 18*(2**t) and first_ap(words) is None
        for cut in range(1,4+t):
            rational_factors(words,3**cut,3**(4+t-cut))
        print(4+t,'digits:',len(words),'points verified')
