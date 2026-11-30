"""Exact referee for isolated unit masks and propagation to short chords."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm


def defects(f):
    for j in range(len(f)):
        for d in range(1, min(j, len(f)-1-j)+1):
            yield j, d, f[j-d]+f[j+d]-2*f[j]


def isolate(source, q, M, gap):
    assert all(v for _, _, v in defects(source))
    L = lcm(*(v.denominator for v in source))
    a = [int(x*L) for x in source]
    shear = 5*(max(map(abs, a))+1)
    a = [v+shear*i for i, v in enumerate(a)]
    t = gap+4
    B = 4*t+gap+11
    values = {role*M+q*i: B*(v-(L if role==2 else 0))+t*role+int(role==2)
              for role in range(3) for i, v in enumerate(a)}
    assert len(values) == 3*len(a)
    largest = max(map(abs, values.values()))
    f = []
    for i in range(2*M+q*(len(a)-1)+1):
        if i not in values:
            largest = 4*largest+4*gap+1
            values[i] = largest
        f.append(values[i])
    height_set = set(f)
    assert len(height_set)==len(f)
    assert all((x+y)%2 or (x+y)//2 not in height_set for x, y in combinations(f, 2))
    expected = {(M+q*j, M+sign*q*d) for j, d, v in defects(source)
                if v==1 for sign in (-1, 1)}
    observed = {}
    for j, d, v in defects(f):
        if abs(v)<=gap:
            observed[j,d] = v
    assert observed == dict.fromkeys(expected, 1)
    centers = {j for j, d in expected}
    endpoints = {j+sign*d for j, d in expected for sign in (-1,1)}
    assert not centers & endpoints
    return len(f), len(observed)


def short_chords(f, s, L):
    m = len(f)
    buckets = Counter()
    for j, d, v in defects(f):
        if v==1:
            buckets[j-d, j%s, (j//s)//L] += 1
    E = sum(buckets.values())
    rho = Fraction(E,m*m)
    assert s*L<=m and L*rho>=4
    observed_pairs = sum(b*(b-1)//2 for b in buckets.values())
    assert observed_pairs >= E*E*L/Fraction(4*m*m) - Fraction(E,2)
    assert observed_pairs >= rho*rho*m*m*L/8
    def histogram(g):
        return Counter(f[i+g]-f[i] for i in range(m-g))
    total = rich = 0
    for h in range(1,L):
        left, right = histogram(h*s), histogram(2*h*s)
        score = sum(n*right[2*u] for u,n in left.items())
        total += score
        if score>=rho*rho*m*m/16:
            assert any(min(n,right[2*u]) >= rho*rho*m/32 for u,n in left.items())
            rich += 1
    assert observed_pairs<=total and rich>=rho*rho*L/16
    return E, observed_pairs, rich


if __name__ == "__main__":
    # Includes the rational, nonintegral simultaneous unit mask from the
    # radius-two run. Its integer simulation has the same doubled mask.
    initial = [Fraction(0), Fraction(0)]
    for v in (1, Fraction(-1,5), Fraction(2,5), Fraction(2,5), Fraction(-1,5), 1):
        initial.append(2*initial[-1]-initial[-2]+v)
    for q, M, H in ((1,8,1),(2,41,99),(3,100,1000)):
        size, marked = isolate(initial, q, M, H)
        print(f"q={q}, M={M}, gap={H}, length={size}, exact unit mask size={marked}")
    # The chord implication allows other zero curvatures. These dense input
    # examples exercise its nonvacuous positive-density parameter range.
    for m, period, s, L in ((384,11,1,128),(512,19,2,160),(768,13,3,180)):
        f = [int(i%period < period//2) for i in range(m)]
        count, pairs, rich = short_chords(f,s,L)
        print(f"chords: m={m}, base step={s}, multipliers<{L}, "
              f"unit rows={count}, paired rows={pairs}, rich multipliers={rich}")
