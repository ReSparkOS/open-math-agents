"""Exact independent checks of the two integer hole claims. Standard library only."""

from collections import Counter
from itertools import combinations, product
from math import gcd, lcm


def is_cap(sites):
    return all((x + z) % 2 or (x + z) // 2 not in sites
               for x, z in combinations(sites, 2))


def difference_count(sites, step):
    return sum(x-step in sites for x in sites)


def check_anchored_weights(n):
    totals = Counter()
    example = None
    for mask in range(1 << n):
        sites = {a for a in range(n) if mask >> a & 1}
        if not is_cap(sites):
            continue
        totals["caps"] += 1
        # Every possible b lies in the range below, including when widths are tiny.
        fibers = {}
        for b in range(-(n-1), 2*n-1):
            centers = {c for c in sites if 2*c-b in sites}
            if len(centers) >= 2:
                fibers[b] = centers
        for step in range(-n, n+1):
            if step == 0:
                continue
            weights = {b: weight for b, centers in fibers.items()
                       if (weight := difference_count(centers, step))}
            assert sum(weights.values()) == (difference_count(sites, step)
                                              * difference_count(sites, 2*step))
            assert sites.isdisjoint(weights)
            exc_plus = {b for b in weights if b+2*step in sites}
            exc_minus = {b for b in weights if b-2*step in sites}
            assert exc_plus.isdisjoint(exc_minus)
            assert all(weights[b] == 1 for b in exc_plus | exc_minus)
            forward = {a for a in sites if a+step in sites and a+3*step in sites}
            backward = {a for a in sites if a-step in sites and a-3*step in sites}
            # Check the actual exceptional locations, a stronger test than their totals.
            assert exc_plus == {a-step for a in forward}
            assert exc_minus == {a+step for a in backward}
            totals["signed tests"] += 1
            totals["weights"] += sum(weights.values())
            totals["plus"] += len(exc_plus)
            totals["minus"] += len(exc_minus)
            if example is None and step > 0 and exc_plus and exc_minus:
                example = (sorted(sites), step, sorted(weights.items()),
                           sorted(exc_plus), sorted(exc_minus))
    assert totals["plus"] == totals["minus"] > 0
    assert example is not None
    print(f'All subsets of [0,{n}): {dict(totals)}')
    print('Actual example (sites, d, nonzero (b,weight), exceptions +, exceptions -):')
    print(example)


def popular(sites):
    # Enumerate ordered triples separately in both factors, before building the lift.
    histogram = Counter(x+z-2*y for x, y, z in product(sorted(sites), repeat=3))
    multiplicity = max(histogram.values())
    return min(v for v, count in histogram.items() if count == multiplicity), multiplicity


def check_balanced_lift(sites, Q, prime):
    assert is_cap(sites)
    assert prime > max(Q, 19)
    assert all(prime % a for a in range(2,prime) if a*a <= prime)
    M = lcm(*range(1,Q+1))
    high = {i+2*M*i*i for i in range(M)}
    assert is_cap(high)
    s, E = popular(sites)
    t, F = popular(high)
    fibers = []
    low = set()
    for tag in (0,4,9):
        for x in sites:
            a = prime*(x-(s if tag == 9 else 0))+tag
            low.add(a)
            fibers.append((tag,a,{u-(t if tag == 9 else 0) for u in high}))
    diameter = max(low) - min(low)
    k = prime*(1+(2*diameter+1)//prime)
    while gcd(k,M) != 1:
        k += prime
    assert k % prime == 0 and k > 2*diameter+1

    A = set()
    roles = {tag:set() for tag in (0,4,9)}
    divisors = [q for q in range(1,M+1) if M % q == 0]
    for tag,a,us in fibers:
        actual = {a+k*u for u in us}
        assert len(actual) == M and A.isdisjoint(actual)
        for q in divisors:
            freq = Counter(v%q for v in actual)
            assert freq == {r:M//q for r in range(q)}
        A.update(actual)
        roles[tag].update(actual)
    assert len(A) == 3*M*len(sites) and is_cap(A)
    for q in divisors:
        assert Counter(x%q for x in A) == {r:len(A)//q for r in range(q)}
    # Count both orders using physical sites only; repeated endpoints cannot be units.
    unit_rows = [(x,y,2*y+1-x) for x,y in product(A,A) if 2*y+1-x in A]
    assert len(unit_rows) == 2*E*F
    patterns = Counter((x%prime,y%prime,z%prime) for x,y,z in unit_rows)
    assert patterns == {(0,4,9):E*F,(9,4,0):E*F}

    # Every mixed reflection is covered, including cross-combinations of
    # translated centers/endpoints from any shared-anchor rectangle.
    reflected = {}
    for endpoint,expected in ((9,prime-1),(0,8)):
        holes = {2*c-r for c,r in product(roles[4], roles[endpoint])}
        assert {v%prime for v in holes} == {expected}
        assert holes.isdisjoint(A)
        reflected[expected] = len(holes)
    print(f'Q={Q}, M={M}, prime={prime}, k={k}, S={sorted(sites)}: '
          f'popular defects (s,E)=({s},{E}), (t,F)=({t},{F}), size={len(A)}, '
          f'ordered physical unit rows={len(unit_rows)}, defects zero proper=0')
    print(f'  uniform mod divisors {divisors} in every individual {M}-site fiber; '
          f'distinct mixed reflected holes by residue {reflected}')


if __name__ == '__main__':
    check_anchored_weights(14)
    check_balanced_lift({0,1,3}, 3, 23)
    check_balanced_lift({0,1,3,4,9}, 4, 29)
