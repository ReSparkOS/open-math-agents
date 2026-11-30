"""Exact checks of the row extraction, anchored modelling and integer lifting."""

from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random


def prime_from(n):
    while any(n % k == 0 for k in range(2, isqrt(n) + 1)):
        n += 1
    return n


def cap(a):
    return all(2*y-x not in a for x in a for y in a if x != y)


def unit_rows(a):
    return [(x, (x+z-1)//2, z) for x in a for z in a if
            (x+z) % 2 == 1 and (x+z-1)//2 in a]


def extract(a, rows):
    n = len(a)
    h = Fraction(len(rows), 2*n*n)
    tau = h*h/64
    neighbors = {x: set() for x in a}
    for x, _, z in rows:
        neighbors[x].add(z)
    heavy = {x for x in a if len(neighbors[x]) >= h*n}
    good = {(x, y) for x in heavy for y in heavy if
            len(neighbors[x] & neighbors[y]) >= tau*n}
    choices = []
    for right in a:
        v = {x for x in heavy if right in neighbors[x]}
        bad = sum((x,y) not in good for x in v for y in v)
        choices.append((len(v)**2 - 16*bad, right, v))
    score, _, v = max(choices)
    assert score >= Fraction(3, 4)*h*h*n*n
    X = {x for x in v if 4*sum((x,y) not in good for y in v) <= len(v)}
    assert len(X) >= h*n/4
    difference = {x-y for x in X for y in X}
    assert len(difference) <= 4*n/(h*tau*tau)
    Y = {y for y in a if 2*sum(y in neighbors[x] for x in X) >= h*len(X)}
    kept = [(x,y,z) for x,y,z in rows if x in X and z in Y]
    assert len(kept) >= h*h*n*n/8
    labelled = {y for _,y,_ in kept}
    S = X | Y | labelled
    translate, union = [], set()
    for t in sorted(Y):
        shifted = {t+x for x in X}
        if union.isdisjoint(shifted):
            translate.append(t)
            union.update(shifted)
    assert all(any(y-t in difference for t in translate) for y in Y)
    assert len(translate) <= 8/(h*h)
    return S, kept


def anchored(S, rows):
    # Use an adversarial diameter, without requiring the modelling prime to
    # track it. All phases and all strict boundary tests below are rational.
    sums = {x+y for x in S for y in S}
    D = {x-y for x in sums for y in sums}
    prime = prime_from(2**22*len(D)+1)
    forbidden = (D | {t-1 for t in D}) - {0}
    rng = Random(314159)
    denom = 65536 * 64
    keep, model, selected = [], {}, []
    # Sample 512 allowed phases. This is a finite witness search only.
    for _ in range(512):
        step, shift = rng.randrange(65537), rng.randrange(denom)
        if any(2*min(r,prime*denom-r) <= denom
               for t in forbidden for r in [((denom+step)*t) % (prime*denom)]):
            continue
        s = {x for x in S if 8*((step*x+shift) % denom) < denom}
        edges = [r for r in rows if all(x in s for x in r)]
        if len(edges) <= len(selected):
            continue
        keep, selected = sorted(s), edges
        model = {x: (((denom+step)*x+shift)//denom) % prime for x in s}
    assert 4096*len(selected) >= len(rows) and len(set(model.values())) == len(keep)
    count_tests = 0
    for x,z,y,w in product(keep, repeat=4):
        r, f = x+z-y-w, (model[x]+model[z]-model[y]-model[w]) % prime
        assert (r == 0) == (f == 0) and (r == 1) == (f == 1)
        count_tests += 1
    # A distinct lift of each point; distinguish original from model triples.
    # Conditional expectation gives an actual deterministic choice.
    decisions = {}
    def contribution(bits):
        total = Fraction()
        for row in selected:
            x,y,z = row
            unknown = sorted(set(row) - bits.keys())
            good = 0
            for choice in product(range(2), repeat=len(unknown)):
                b = bits | dict(zip(unknown, choice))
                u,v,w = (model[t]+prime*b[t] for t in row)
                good += u+w-2*v == 1
            total += Fraction(good, 2**len(unknown))
        return total
    start = contribution({})
    assert start >= Fraction(len(selected),4)
    for x in keep:
        one = decisions | {x: 1}
        zero = decisions | {x: 0}
        decisions = one if contribution(one) > contribution(zero) else zero
    lifted = {model[x]+prime*decisions[x] for x in keep}
    assert cap(lifted) and contribution(decisions) >= start
    return prime, len(keep), len(selected), count_tests, int(contribution(decisions)), lifted


def sharp_example(letters, k):
    m = max(letters)+1
    base = 64*m+64
    defects = {}
    for x,y,z in product(letters, repeat=3):
        t = x+z-2*y
        defects[t] = defects.get(t,0)+1
    t = max(defects,key=defects.get)
    groups = []
    for j in range(1,k+1):
        groups.append({tag+base**j*(3*m+x-(t if tag == 9 else 0))
                       for x in letters for tag in [0,4,9]})
    A = set.union(*groups)
    R = 2*defects[t]
    assert cap(A) and len(unit_rows(A)) == k*R
    for group in groups:
        assert len(unit_rows(group)) == R
    return groups, R


def check_pieces(groups, R, subsets):
    k = len(groups)
    trials = 0
    for S in subsets:
        pieces = [S & group for group in groups]
        for i in range(k):
            for j in range(i):
                sums = {x+y for x in pieces[i] for y in pieces[j]}
                # In this three-tag example a low-tag sum has at most two
                # ordered representations since {0,4,9} is Sidon.
                assert len(pieces[i])*len(pieces[j]) <= 2*len(sums)
        sums = {x+y for x in S for y in S}
        assert len(unit_rows(S)) <= R+2*k*len(sums)
        trials += 1
    return trials


def main():
    examples = 0
    for mask in range(1, 1<<12):
        a = {j for j in range(12) if mask >> j & 1}
        if not cap(a):
            continue
        rows = unit_rows(a)
        for edges in (rows, rows[::2]):
            if edges:
                extract(a,edges)
                examples += 1
    print(f"distinct whole or designated edge instances checked={examples}")
    letters = {0,2,3,7,8,10,15,19,21,24,26}
    assert cap(letters)
    span = 10**45+1234567
    residuals = {}
    for x,y,z in product(letters, repeat=3):
        v = x+z-2*y
        residuals[v] = residuals.get(v,0)+1
    t = max(residuals,key=residuals.get)
    A = ({32*x for x in letters} | {32*(span+x)+4 for x in letters} |
         {32*(2*span-t+x)+9 for x in letters})
    rows = unit_rows(A)
    assert len(rows) == 2*residuals[t] and cap(A)
    S, relevant = extract(A,rows)
    modulus, model_size, modeled, count, lifted, result = anchored(S,relevant)
    assert 2*modulus < max(A)-min(A)
    print(f"huge-diameter cap: n={len(A)} rows={len(rows)} decimal digits in span={len(str(max(A)-min(A)))}")
    print(f"selected subcap={len(S)} designated rows={len(relevant)} model modulus={modulus}")
    print(f"anchored image={model_size} designated modular rows={modeled} four-point checks={count}")
    print(f"designated ordinary rows retained={lifted} actual ordinary rows={len(unit_rows(result))}")
    tiny, R = sharp_example({0},3)
    sites = sorted(set.union(*tiny))
    trials = check_pieces(tiny, R, ({x for i,x in enumerate(sites) if mask >> i & 1}
                                     for mask in range(1<<len(sites))))
    print(f"sharpness: {trials} exhaustive pieces of 3 independent 3-site clusters")
    groups, R = sharp_example(letters,4)
    sites = sorted(set.union(*groups))
    rng = Random(42)
    more = check_pieces(groups, R, ({x for x in sites if rng.randrange(3)==0} for _ in range(80)))
    print(f"sharpness: {len(sites)} sites, {R} unit rows per cluster; {more} further restricted-piece checks")


if __name__ == "__main__":
    main()
