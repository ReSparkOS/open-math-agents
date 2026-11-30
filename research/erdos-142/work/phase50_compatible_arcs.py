"""Exact compatible ternary-role arc certificates in the cap modulo 17^2.

At the specified positive Fourier frequency, exhaust all compatible physical
centers and all nontrivial centered arc radii 1..7. The signed Fourier tests
use rationally enclosed cosines. All geometric counts use integer residues.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


P = 17
T = 6
RADII = tuple(range(1, 8))
SCALE = 10**9


def greedy_cap():
    z = []
    for x in range(P * P):
        if all(all(diff % (P * P) for diff in
                   (x + y - 2*v, x + v - 2*y, y + v - 2*x))
               for y, v in combinations(z, 2)):
            z.append(x)
    assert all((x + y - 2*v) % (P * P) != 0
               for x, y in combinations(z, 2) for v in z)
    return z


def atan_bounds(d):
    terms = [F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(12)]
    # Alternating series at 1/d; adjacent truncations bracket the result.
    lower, upper = sorted((sum(terms[:-1]), sum(terms)))
    return lower, upper


def cos_bounds():
    # Machin's identity gives pi=16 atan(1/5)-4 atan(1/239).
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    assert F(333,106) < pi_lo < pi_hi < F(355,113)

    def approx(x):
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(13))

    bounds = []
    for j in range(P):
        k = min(j, P-j)
        lower, upper = 2*k*pi_lo/P, 2*k*pi_hi/P
        # Cosine decreases on [0,pi]. The derivative remainder of the
        # degree-24 Maclaurin polynomial is bounded by x^25/25!.
        error = upper**25/factorial(25)
        left = (approx(upper)-error)*SCALE
        right = (approx(lower)+error)*SCALE
        bounds.append((left.numerator//left.denominator,
                       -((-right.numerator)//right.denominator)))
    assert max(hi-lo for lo, hi in bounds) <= 5
    return bounds


def surely_ge(bounds, threshold):
    lo, hi = bounds
    if lo >= threshold:
        return True
    assert hi < threshold, "ambiguous interval for an exact magnitude test"
    return False


def surely_le(bounds, threshold):
    lo, hi = bounds
    if hi <= threshold:
        return True
    assert lo > threshold, "ambiguous interval for an exact signed test"
    return False


def signed_rows(fibers, beta):
    bounds = cos_bounds()

    def mean_bounds(residues):
        angles = [bounds[z % P] for z in residues]
        return tuple(F(sum(pair[j] for pair in angles), SCALE*len(angles))
                     for j in (0, 1))

    strong = {}
    for a, fiber in fibers.items():
        for freq in (T, 2*T):
            bounds_sq = mean_bounds(freq*(u-v) for u, v in product(fiber, repeat=2))
            strong[a,freq] = surely_ge(bounds_sq, (beta/5)**2)
    eligible, witnessed = [], []
    for a, b in product(fibers, repeat=2):
        c = (2*b-a) % P
        if a == b or c not in fibers:
            continue
        k = (a+c-2*b)//P
        eligible.append((a,b,c,k))
        defects = [k+u+w-2*v for u,v,w in product(fibers[a],fibers[b],fibers[c])]
        assert all(d % P for d in defects)
        signed = mean_bounds(T*d for d in defects)
        if (strong[a,T] and strong[b,2*T] and strong[c,T]
                and surely_le(signed, -beta**3/72)):
            witnessed.append((a,b,c,k))
    return eligible, witnessed


def arc(center, freq, radius):
    return {u for u in range(P) if min((freq*(u-center)) % P,
                                       (-freq*(u-center)) % P) <= radius}


def search(fibers, witnessed, radii_menu=RADII):
    best = None
    searched = 0
    for carry in (-1, 0, 1):
        rows = [row for row in witnessed if row[3] == carry]
        # A bit is set precisely when the actual occupancy exceeds the
        # individual fiber baseline, not the average across all low sites.
        masks = {}
        for role, freq in enumerate((T, 2*T, T)):
            for center, radius in product(range(P), radii_menu):
                window = arc(center, freq, radius)
                mask = 0
                for j, row in enumerate(rows):
                    f = fibers[row[role]]
                    if P*len(f & window) > len(f)*len(window):
                        mask |= 1 << j
                masks[role,center,radius] = mask
        for sa, sc in product(range(P), repeat=2):
            sb = ((sa+sc+carry)*pow(2,-1,P)) % P
            for ra, rb, rc in product(radii_menu, repeat=3):
                mask = masks[0,sa,ra] & masks[1,sb,rb] & masks[2,sc,rc]
                count = mask.bit_count()
                searched += 1
                if best is None or count > best[0]:
                    chosen = [row for j,row in enumerate(rows) if (mask >> j) & 1]
                    best = (count, carry, (sa,sb,sc), (ra,rb,rc), chosen)
    assert searched == 3*P**2*len(radii_menu)**3
    return best, searched


def replay(fibers, witnessed, best):
    count, carry, centers, radii, recorded = best
    sa,sb,sc = centers
    assert (sa + sc + carry - 2*sb) % P == 0
    windows = [arc(s,f,r) for s,f,r in zip(centers,(T,2*T,T),radii)]
    potential = [(u,v,w) for u,v,w in product(*windows)
                 if (u+w-2*v+carry) % P == 0]
    assert centers in potential
    exact = []
    min_gain = None
    for a,b,c,k in witnessed:
        if k != carry:
            continue
        roles = [fibers[a],fibers[b],fibers[c]]
        hits = [f & w for f,w in zip(roles,windows)]
        gains = [F(len(h),len(window))-F(len(f),P)
                 for h,window,f in zip(hits,windows,roles)]
        if min(gains) <= 0:
            continue
        assert all(hits)
        assert not any(u in hits[0] and v in hits[1] and w in hits[2]
                       for u,v,w in potential)
        assert not any(((a+P*u)+(c+P*w)-2*(b+P*v)) % (P*P) == 0
                       for u,v,w in product(*hits))
        min_gain = min(gains) if min_gain is None else min(min_gain, *gains)
        exact.append((a,b,c,k))
    assert exact == recorded and len(exact) == count and count > 0
    return len(potential), min_gain


if __name__ == "__main__":
    sites = greedy_cap()
    all_fibers = {a: {x//P for x in sites if x % P == a} for a in range(P)}
    fibers = {a:f for a,f in all_fibers.items() if len(f) >= 2}
    eligible, witnessed = signed_rows(fibers, F(2,P))
    assert len(eligible) == 70 and len(witnessed) == 54
    best, searched = search(fibers,witnessed)
    potential, min_gain = replay(fibers,witnessed,best)
    count, carry, centers, radii, rows = best
    ncarry = sum(k == carry for a,b,c,k in witnessed)
    print(f"p={P}, greedy cap size={len(sites)}, cutoff=2/{P}, t={T}; "
          f"{len(witnessed)} of {len(eligible)} proper ordered APs are signed witnesses.")
    print(f"Exhausted {searched} choices over all three carries, all compatible centers, "
          f"and radius menu {RADII} for each role.")
    print(f"Maximum covered={count}; carry={carry} with {ncarry} signed witnesses. "
          f"Physical centers={centers}, radii={radii} in frequencies ({T},{2*T},{T}).")
    print(f"Per covered low AP: potential fine completions={potential}, "
          f"occupied completions=0; minimum role density gain={min_gain}.")
    print("All covered (left, middle, right) triples:", [r[:3] for r in rows])
    for fixed_radius in (3,4):
        fixed, checked = search(fibers, witnessed, (fixed_radius,))
        pot, gain = replay(fibers, witnessed, fixed)
        number, k, centers, _, _ = fixed
        print(f"Fixed width {2*fixed_radius+1}/{P}, {checked} choices: "
              f"maximum covered={number}, carry={k}, centers={centers}, "
              f"potential completions={pot}, occupied completions=0, "
              f"minimum role density gain={gain}.")
