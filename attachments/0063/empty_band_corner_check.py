"""Independent check of board 0061 (Empty-band-completion.md), the residual-corner argument, written from the statement only.

Corner: p = (1/2 - u, 1/6 - v), u, v > 0, s = u + v < 1/36.  Circle t -> P(t) = p + t (2, -3) (mod 1); midpoints on it
are t_m = (t1 + t2)/2 mod 1/2 (the direction is primitive).  T = open interiors of the three limiting EHPS polygons
(source_regions with t = 2/3, eps = 0).  For each sampled (u, v), exact rationals:
 (a) the interval table: P(t) in the stated polygon for t on a fine rational mesh of each open interval (and at the
     closed outer ends 2/5 and 71/100);
 (b) the finite parameter set F = {0, h} u (q^-1 Z cap ([2/5, 71/100] minus [1/2 - s, 1/2 + u/2])) with q a multiple
     of 100, 1/q < min(s/4, 1/400), h in q^-1 Z strictly between 1/4 - s and 1/4 - s/2:  P(F - {0}) inside T, and every
     t in F is the middle of two DISTINCT parameters of F (t1 != t2 mod 1) -- found by search, not read off the table;
 (c) the specific rows of the table adjacent to the gap (t -/+ 1/20) and the h row.
"""
import sys, itertools
from fractions import Fraction as Q
exec(open(sys.argv[1]).read().split("W = json.load")[0])      # polygon helpers from analyze_witness.py
REG = source_regions(t=Q(2, 3), eps=Q(0))
def inT(pnt, which=None):
    x, y = pnt[0] % 1, pnt[1] % 1
    regs = REG if which is None else [REG[which]]
    return any(inside(R, (x, y)) for R in regs)
def P(p, t): return (p[0] + 2 * t, p[1] - 3 * t)
fails = []; checked = 0; kinds_ok = dict(gap_sites=0, core_sizes=[], q=[])
samples = []
K = 12
for i in range(1, K + 1):
    for j in range(1, K + 1):
        u = Q(i, K + 1) * Q(1, 36); v = Q(j, K + 1) * Q(1, 36)
        if u + v < Q(1, 36): samples.append((u, v))
samples += [(Q(1, 36) * Q(1, 1000), Q(1, 36) * Q(1, 1000)), (Q(1, 36) * Q(998, 1000), Q(1, 36) * Q(1, 1000)), (Q(1, 36) * Q(1, 1000), Q(1, 36) * Q(998, 1000))]
for (u, v) in samples:
    s = u + v; p = (Q(1, 2) - u, Q(1, 6) - v)
    # (a) interval table on a mesh (open intervals: interior mesh points; closed ends 2/5 and 71/100 included)
    M = 400
    for (lo, hi, which, closed_lo, closed_hi) in [(Q(1, 4) - s, Q(1, 4) + u / 2, 1, False, False),
                                                  (Q(2, 5), Q(1, 2) - s, 2, True, False),
                                                  (Q(1, 2) + u / 2, Q(71, 100), 0, False, True)]:
        pts = [lo + (hi - lo) * Q(k, M) for k in range(1, M)]
        if closed_lo: pts.append(lo)
        if closed_hi: pts.append(hi)
        for t in pts:
            if not inT(P(p, t), which): fails.append(('interval', float(u), float(v), float(t), which))
    # (b) the finite core
    qq = 100
    while not (Q(1, qq) < min(s / 4, Q(1, 400))): qq += 100
    hs = [Q(k, qq) for k in range(int((Q(1, 4) - s) * qq) - 1, int((Q(1, 4) - s / 2) * qq) + 2) if Q(1, 4) - s < Q(k, qq) < Q(1, 4) - s / 2]
    if not hs: fails.append(('no h', float(u), float(v), qq)); continue
    h = hs[0]
    lo_k = int(Q(2, 5) * qq); hi_k = int(Q(71, 100) * qq)
    long_ = [Q(k, qq) for k in range(lo_k, hi_k + 1) if Q(2, 5) <= Q(k, qq) <= Q(71, 100) and not (Q(1, 2) - s <= Q(k, qq) <= Q(1, 2) + u / 2)]
    F = sorted(set([Q(0), h] + long_)); Fs = set(F)
    for t in F:
        if t != 0 and not inT(P(p, t)): fails.append(('core site not in T', float(u), float(v), float(t)))
    for t in F:
        ok = False
        # endpoints t1, t2 with t1 + t2 = 2t (mod 1) and t1 != t2: try likely partners first, then every parameter
        guesses = [t - Q(1, qq), t + Q(1, qq), t - Q(1, 20), t + Q(1, 20), Q(0), h, 2 * h, Q(45, 100), Q(55, 100), Q(42, 100), Q(4, 5) - h]
        for t1 in itertools.chain((g % 1 for g in guesses), F):
            if t1 not in Fs: continue
            t2 = (2 * t - t1) % 1
            if t2 in Fs and t2 != t1: ok = True; break
        if not ok: fails.append(('no strict row', float(u), float(v), float(t)))
    # (c) the gap-adjacent rows and the h row as stated
    for t in long_:
        if t in (Q(2, 5), Q(71, 100)): continue          # the two outer ends have their own rows, checked below
        nb = (t - Q(1, qq) in Fs) and (t + Q(1, qq) in Fs)
        if not nb:
            if not (t - Q(1, 20) in Fs and t + Q(1, 20) in Fs): fails.append(('gap row', float(u), float(v), float(t)))
    if not (Q(0) in Fs and 2 * h in Fs): fails.append(('h row', float(u), float(v)))
    if not (h in Fs and (Q(4, 5) - h) in Fs and h != Q(4, 5) - h): fails.append(('2/5 row', float(u), float(v)))
    if not (Q(0) in Fs and Q(42, 100) in Fs): fails.append(('71/100 row', float(u), float(v)))
    if not (Q(45, 100) in Fs and Q(55, 100) in Fs): fails.append(('0 row', float(u), float(v)))
    kinds_ok['gap_sites'] += sum(1 for t in long_ if t not in (Q(2, 5), Q(71, 100)) and not ((t - Q(1, qq) in Fs) and (t + Q(1, qq) in Fs)))
    kinds_ok['core_sizes'].append(len(F)); kinds_ok['q'].append(qq)
    checked += 1
print('corner samples checked: %d (u, v from a %dx%d mesh plus 3 extreme corners); failures: %d' % (checked, K, K, len(fails)))
print('  grid orders q from %d to %d; core sizes from %d to %d sites; gap-adjacent sites checked: %d' % (min(kinds_ok['q']), max(kinds_ok['q']), min(kinds_ok['core_sizes']), max(kinds_ok['core_sizes']), kinds_ok['gap_sites']))
for f in fails[:20]: print('  FAIL', f)
