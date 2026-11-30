"""Exact integer checks for mixed energies and affine synchronization on coarse AP graphs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def subgroup(p, generators):
    seen = {1}
    stack = [1]
    while stack:
        s = stack.pop()
        for t in generators:
            u = s*t % p
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return sorted(seen)


def diffs(p, row):
    return Counter((x-y) % p for x in row for y in row)


def is_cap(p, row):
    return all((x+y)*pow(2, -1, p) % p not in row for x, y in combinations(row, 2))


def audit(p, r, base):
    assert is_cap(p, base) and r*r < p
    slopes = subgroup(p, range(2, r+1))
    labels = {s: 5**j for j,s in enumerate(slopes)}
    anchor = {s: 2*labels[s] for s in slopes}
    rows = {anchor[s]: {s*x % p for x in base} for s in slopes}
    anchor_rows = [rows[anchor[s]] for s in slopes]
    edges = set()
    energies = set()
    b = len(base)
    for s in slopes:
        for t in range(2, r+1):
            k = s*t % p
            mid = labels[s] + labels[k]
            assert mid not in rows
            rows[mid] = {s*(x+p//4) % p for x in base}
            lo, hi = sorted((anchor[s], anchor[k]))
            edges.add((lo,mid,hi))
            left, middle, right = rows[lo], rows[mid], rows[hi]
            sums = Counter((x+y) % p for x in left for y in right)
            assert all((2*z) % p not in sums for z in middle)
            dl, dr = diffs(p,left), diffs(p,right)
            quadruples = sum(dl[d]*dr[d] for d in dl)
            assert quadruples == sum(n*n for n in sums.values())
            mixed = Fraction(p*quadruples, b**4)
            assert mixed >= Fraction(p,len(sums)) >= Fraction(p,(1+t)*max(base)+1)
            energies.add(mixed)
    coarse = set(rows)
    actual = {(i,(i+k)//2,k) for i,k in combinations(sorted(coarse),2)
              if (i+k)%2 == 0 and (i+k)//2 in coarse}
    assert actual == edges and all(is_cap(p,row) for row in rows.values())
    flat = {2*p*i+x for i,row in rows.items() for x in row}
    assert all((x+y)%2 or (x+y)//2 not in flat for x,y in combinations(flat,2))

    # Sum of Fourier powers across every multiplicative slope at a fixed
    # nonzero frequency, computed by differences and the exact cyclotomic sum.
    all_slopes = [diffs(p, {s*x % p for x in base}) for s in range(1,p)]
    total = sum(all_slopes, Counter())
    assert all(total[d] == b*(b-1) for d in range(1,p))
    assert total[0] == (p-1)*b
    complete_power = Fraction(total[0]-total[1], p*p)
    beta = Fraction(b,p)
    assert complete_power == beta*(1-beta)
    # On full orbits the upper estimate for a single frequency is simultaneous
    # equality at every nonzero frequency; the sparse sample tests a subgroup.
    if len(slopes)==p-1:
        assert sum((diffs(p,row) for row in anchor_rows),Counter()) == total
    print(f"p={p} r={r} subgroup={len(slopes)} coarse_rows={len(rows)} "
          f"coarse_APs={len(edges)} integer_set={len(flat)} min_edge_energy={min(energies)} "
          f"max_frequency_power_bound={complete_power/len(slopes)}")


def positive_example():
    p, base = 101, {0,1,3,4}
    beta = Fraction(len(base),p)
    # Five identical anchor rows and one shifted midpoint for every pair give
    # the complete endpoint graph. Its spectral gap is at least one.
    assert is_cap(p,base)
    assert not {(x+y)%p for x in base for y in base} & {2*(z+p//4)%p for z in base}
    energy = sum(n*n for n in diffs(p,base).values())
    excess = Fraction(p*energy-len(base)**4, p**4)
    S = excess/(beta*(1-beta))
    best = max(Fraction(sum((s*x+b)%p<p//2 for x in base),p//2)-beta
               for s in range(1,p) for b in range(p))
    assert best >= 4*S/9  # stronger than 4S/pi²
    print(f"common_half_interval all_5_anchor_rows density_gain={best} power_bound={S}")


if __name__ == "__main__":
    audit(59,2,{0,1,3,4})
    audit(101,4,{0,1,3,4})
    audit(127,2,{0,1,3,4,9,10})
    positive_example()
