"""Refinement of corner_hole_exact.py for the zero sheet: cover it by thin slices a in [a_i, a_{i+1}] with the rigorous
lower bound n > m_i = min U(a/2) * (C - a_{i+1})/(C - a_{i+1}/2) <= U(a/2)(C - a)/(C - a/2) (the zero-tag condition with
trim 1e-12 dropped from (1+e), C = L - 1e-12), intersected with the roof branches. Then redo the pairs old+zero."""
import sys, itertools
from fractions import Fraction as F
exec(open('corner_hole_exact.py').read().split('tri = [')[0])
tri = [(-1, 0, -(AC + D)), (0, -1, -1), (1, 1, 1 + AC + ETA)]
C = L - F(1, 10 ** 12)
def U(a): return min(L - a, H, max(h, h + a - a0))
def Umin(lo, hi):           # piecewise linear: min over [lo, hi] at endpoints or interior breakpoints (of U(a/2))
    cands = [lo, hi] + [x for x in (2 * a0, 2 * (L - H), 2 * (H - h + a0)) if lo < x < hi]
    return min(U(x / 2) for x in cands)
def zero_slices(nsl, crop=True):
    top = CROP_A if crop else half; out = []
    for i in range(nsl):
        lo, hi = top * i / nsl, top * (i + 1) / nsl
        m = Umin(lo, hi) * (C - hi) / (C - hi / 2)
        for j, P in enumerate(strip([(1, 0, lo), (-1, 0, -hi), (0, 1, m)])):
            if P: out.append(('zero[%d].%d' % (i, j), to_phys(P, (0, 0))))
    return out
def hits(P1s, P2s):
    bad = []
    for (n1, P1) in P1s:
        for (n2, P2) in P2s:
            Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
            for k in itertools.product((0, 1, 2), repeat=2):
                R = [(x - k[0], y - k[1]) for x, y in Q]
                for hp in tri:
                    R = cc.clip(R, *hp)
                    if not R: break
                if R and cc.area(R) > 0: bad.append((n1, n2, k, float(cc.area(R))))
    return bad
olds = [('old%d' % i, P) for i, P in enumerate(old) if P]
odds = [('odd%s.%d' % (t, j), to_phys(P, t)) for t in ((1, 0), (0, 1)) for j, P in enumerate(strip([])) if P]
for nsl in (200, 2000):
    for crop in (True, False):
        Z = zero_slices(nsl, crop)
        b1 = hits(olds, Z); b2 = hits(odds, Z) if nsl == 200 else []
        print('%d slices, %s: old+zero hits %d %s | odd+zero hits %d' % (nsl, 'crop' if crop else 'NO crop', len(b1), b1[:3], len(b2)), flush=True)
