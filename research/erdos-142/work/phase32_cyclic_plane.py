"""Exhaust F7²->F5 graph colorings by the seven parallel row patterns."""
from itertools import combinations, product
from collections import Counter
from functools import reduce
from operator import or_


def row_ok(f):
    return all((f[(x+d)%7] + f[(x-d)%7] - 2*f[x]) % 5
               for x in range(7) for d in (1,2,3))


def first_orbit(row):
    return {tuple((k*row[(dx*x+i)%7]+b)%5 for x in range(7))
            for k in (1,2,3,4) for b in range(5)
            for dx in range(1,7) for i in range(7)}


def line_rules(y):
    """Return earlier layers and coefficients interpolating the new layer at y."""
    out = set()
    for d in (1,2,3):
        for mid in range(7):
            left, right = (mid-d)%7, (mid+d)%7
            if max(left,mid,right) != y:
                continue
            # Solve f(left)+f(right)-2f(mid)=0 for the last assigned value.
            coefs = {left:1,mid:-2,right:1}
            den = pow(-coefs.pop(y),-1,5)
            (a,i),(b,j) = sorted(coefs.items())
            out.add((a,b,i*den%5,j*den%5))
    return sorted(out)


def check_strip_hitting_number():
    """Every hitting set spans the plane; fix its first affine basis."""
    points = list(product(range(7), repeat=2))
    strips = set()
    for a,b in [(0,1)] + [(1,b) for b in range(7)]:
        for h in range(7):
            for step in (1,2,3):
                span = {(h+step*i) % 7 for i in range(4)}
                strips.add(frozenset(p for p in points if (a*p[0]+b*p[1]) % 7 in span))
    assert len(strips) == 168
    strips = sorted(strips, key=sorted)
    mask = {p:sum(1<<t for t,s in enumerate(strips) if p in s) for p in points}
    base = ((0,0),(1,0),(0,1))
    seen = reduce(or_, (mask[p] for p in base))
    target = (1<<len(strips))-1
    for k in (3,4,5):
        example = next((extra for extra in combinations(set(points)-set(base), k-3)
                        if reduce(or_, (mask[p] for p in extra), seen)==target), None)
        assert (example is not None)==(k==5)
    certified = base + ((0,3),(3,0))
    assert all(set(certified) & s for s in strips)
    print("Affine four-layer strips: 168. Minimum hitting set: 5; witness", certified)


def main():
    words = tuple(row for row in product(range(5), repeat=7) if row_ok(row))
    assert len(words) == 1120
    reps, left = [], set(words)
    while left:
        rep = min(left)
        orbit = first_orbit(rep)
        assert orbit <= left
        print("first row", rep, "orbit", len(orbit))
        reps.append(rep)
        left -= orbit
    # Each bit is one permitted full 7-site row.
    bit_tables = [[sum(1<<i for i,r in enumerate(words) if r[x]==v)
                   for v in range(5)] for x in range(7)]
    rules = [line_rules(y) for y in range(7)]
    totals = Counter()

    def extend(rows):
        y = len(rows)
        totals[y] += 1
        if y==7:
            raise AssertionError(("F7² witness", rows))
        viable = (1<<len(words))-1
        for a,b,alpha,beta in rules[y]:
            for x in range(7):
                banned = {(alpha*rows[a][(x+(a-y)*dx)%7] +
                           beta*rows[b][(x+(b-y)*dx)%7]) % 5
                          for dx in range(7)}
                for v in banned:
                    viable &= ~bit_tables[x][v]
                if not viable:
                    return
        while viable:
            bit = viable & -viable
            extend(rows+[words[bit.bit_length()-1]])
            viable -= bit

    for rep in reps:
        extend([rep])
    assert totals == {1:2,2:2240,3:175}
    print("partial row counts", sorted(totals.items()))
    print("No F7^2->F5 graph avoids all proper arithmetic progressions.")
    check_strip_hitting_number()


if __name__ == "__main__":
    main()
