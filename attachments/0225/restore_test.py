"""0223 idea: restore the deleted points (the tag-01 notch triangle; the zero-sheet crop slice) at the TOP height tier.
First-order obstruction: a restored point y at the top tier cannot be the midpoint of two lower-tier points, i.e.
2y mod 1 (its base w) must avoid the sumset of the retained lower tiers.  Lower tiers are covered by convex SUPERSETS
(old polygons, odd sheets with the notch, zero sheet slices with the crop), so a base found uncovered is genuinely
uncovered; a covered base comes with an explicit pair of pieces.  Parameters of the verified notched tile."""
import sys, itertools
import numpy as np
from fractions import Fraction as F
sys.argv = ['notch_check_eps2.py', '153/265', '35/702', '1/365', '9/848']
src = open('notch_check_eps2.py').read().split('# areas')[0]
exec(src)
lower = [('old%d' % i, P) for i, P in enumerate(old) if P]
for t in ((1, 0), (0, 1)):
    for j, P in enumerate(strip(NOTCH_BASE if t == (0, 1) else [])):
        if P: lower.append(('odd%s.%d' % (t, j), to_phys(P, t)))
lower += zero_slices(400, True)
sums = []
for (n1, P1), (n2, P2) in itertools.combinations_with_replacement(lower, 2):
    Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
    for k in itertools.product((0, 1, 2), repeat=2):
        Qk = np.array([(float(x - k[0]), float(y - k[1])) for x, y in Q])
        if Qk[:, 0].max() < 0 or Qk[:, 0].min() > 1 or Qk[:, 1].max() < 0 or Qk[:, 1].min() > 1: continue
        sums.append((n1, n2, k, Qk))
print('lower pieces %d, relevant shifted pair sums %d' % (len(lower), len(sums)), flush=True)
def cr(P): return (P[1][0] - P[0][0]) * (P[2][1] - P[0][1]) - (P[1][1] - P[0][1]) * (P[2][0] - P[0][0])
def inside(Qk, X):           # convex polygon (counter-clockwise hull) containment, closed
    ok = np.ones(len(X), bool)
    for i in range(len(Qk)):
        a, b = Qk[i], Qk[(i + 1) % len(Qk)]
        ok &= (b[0] - a[0]) * (X[:, 1] - a[1]) - (b[1] - a[1]) * (X[:, 0] - a[0]) >= -1e-15
    return ok
rng = np.random.default_rng(11)
def test(name, base_poly_an, nsamp=200000):
    """base_poly_an: polygon in (a, n); bases w = (1 - a, 1 - b), b = L - a - n"""
    P = np.array([(float(a), float(n)) for a, n in base_poly_an])
    lo, hi = P.min(0), P.max(0); pts = []
    while sum(len(p) for p in pts) < nsamp:
        X = rng.uniform(lo, hi, (4 * nsamp, 2)); pts.append(X[inside(P if cr(P) > 0 else P[::-1], X)])
    A = np.concatenate(pts)[:nsamp]; Lf = float(L)
    W = np.stack([1 - A[:, 0], 1 - (Lf - A[:, 0] - A[:, 1])], 1) % 1.0
    cov = np.zeros(len(W), bool); who = {}
    wlo, whi = W.min(0), W.max(0)
    rel = [(n1, n2, k, Qk) for (n1, n2, k, Qk) in sums if not (Qk[:, 0].max() < wlo[0] or Qk[:, 0].min() > whi[0] or Qk[:, 1].max() < wlo[1] or Qk[:, 1].min() > whi[1])]
    print('  bases in [%.4f,%.4f]x[%.4f,%.4f]; %d pair sums meet that box' % (wlo[0], whi[0], wlo[1], whi[1], len(rel)), flush=True)
    for (n1, n2, k, Qk) in rel:
        c = inside(Qk if cr(Qk) > 0 else Qk[::-1], W)
        if c.any():
            new = c & ~cov; who[(n1.split('[')[0], n2.split('[')[0], k)] = who.get((n1.split('[')[0], n2.split('[')[0], k), 0) + int(new.sum()); cov |= c
    print('%s: %d sampled bases, covered by lower-tier pair sums: %.4f; uncovered %.4f; first covering pairs %s' %
          (name, len(W), cov.mean(), 1 - cov.mean(), sorted(who.items(), key=lambda kv: -kv[1])[:4]), flush=True)
notch_tri = poly_from([(1, 0, 0), (-1, 0, -half), (0, 1, EPS), (-1, -1, -L), (0, -1, -H), (1, -1, half - 2 * HN + EPS)])
test('notch triangle (tag 01) restored at the top tier', notch_tri)
crop_region = poly_from([(1, 0, CROP_A), (-1, 0, -half), (0, 1, EPS), (-1, -1, -L), (0, -1, -H), (0, -1, -h)])   # superset in (a,n) (roof branch n<h)
test('zero-sheet crop slice (superset, branch n<h) restored at the top tier', crop_region)
