"""Independent referee of the 0101 seven-polygon tile, from the definitions in Seven-polygon-lower-bound.md only.
Adds to indep_check.py: the seventh polygon (tag (0,0)), the two scores f1 = n/(C-a), f2 = 7tn/(t+b), the rank
J = max((C-a) f1^k, (t+b) f2^k); tests  max f(q) >= (1+delta) max f(r)  and  J_q/J_r > 5/2  on random mixed rows."""
import sys, math
from fractions import Fraction as F
import numpy as np
exec(open('indep_check.py').read().split('# ---------- numpy membership')[0].split('areas = {k')[0])
T = F(1, 50); DEL = F(11, 22500)
# seventh polygon in base coordinates v (a = 1 - vx, b = 1 - vy):  9/50 < a < 121/400,
#   1/6 - (18/25) a < b < min(143/2000 - a/5, 121/1000 - 2a/5), plus the strip eta < n < 1/3 (n = vx + vy - 3/2)
def A_(c): return c          # helper: write constraints  alpha*vx + beta*vy > gamma
SEVENTH = [(-1, 0, -(1 - F(9, 50))), (1, 0, 1 - F(121, 400)),             # a > 9/50  <=> vx < 41/50 ; a < 121/400 <=> vx > 279/400
           # b > 1/6 - 18a/25  <=> 1 - vy > 1/6 - 18(1 - vx)/25  <=> -vy - (18/25) vx > 1/6 - 18/25 - 1
           (-F(18, 25), -1, F(1, 6) - F(18, 25) - 1),
           # b < 143/2000 - a/5 <=> 1 - vy < 143/2000 - (1 - vx)/5 <=> vy - vx/5 > 1 - 143/2000 + 1/5 - ... solve:
           (F(1, 5), 1, F(6, 5) - F(143, 2000)),
           # b < 121/1000 - 2a/5 <=> 1 - vy < 121/1000 - 2(1 - vx)/5 <=> vy - (2/5) vx > 1 - 121/1000 - 2/5
           (F(2, 5), 1, F(7, 5) - F(121, 1000))]
OLDP = VBASE + PATCH
NEWP = VBASE + SEVENTH
a6 = area(poly_of(OLDP)); a7 = area(poly_of(NEWP)); aV = area(poly_of(VBASE))
olds = sum(area(poly_of(v)) for v in OLD.values())
theta7 = olds + 2 * aV / 4 + a6 / 4 + a7 / 4
print('seventh polygon: base area %s, physical area %s (claimed added 1342669/3369600000: %s)' % (a7, a7 / 4, a7 / 4 == F(1342669, 3369600000)))
print('vertices of its closure in (a,b):', sorted({(1 - x, 1 - y) for x, y in poly_of(NEWP)}))
print('overlap with the earlier zero-bit base (should be 0):', area(poly_of(OLDP + SEVENTH)))
print('theta = %s = %.14f ; claimed 17164320660371/58500000000000: %s ; coefficient %.14f'
      % (theta7, float(theta7), theta7 == F(17164320660371, 58500000000000), 2 * math.sqrt(math.log2(1 / float(theta7)))))
# the two quadratic margins of case 3
a = F(1)  # symbolic check by sampling the exact rational quadratics on a fine grid + exact vertex form
def q1(a): b = F(143, 2000) - a / 5; return 7 * T * (L - a - b) * (C - a / 2) - (1 + DEL) * NN * (T + b)
def q2(a): b = F(121, 1000) - 2 * a / 5; return (L - a - b) * (T + L - NN - a / 2) - (1 + DEL) * NN * (T + b)
def qmin(f):   # exact minimum of a quadratic from three values
    y0, y1, y2 = f(F(0)), f(F(1)), f(F(2)); c2 = (y2 - 2 * y1 + y0) / 2; c1 = y1 - y0 - c2; return c2, y0 - c1 * c1 / (4 * c2)
print('case-3 quadratics: (leading coeff, minimum over R):', qmin(q1), qmin(q2), ' claimed minima 931193399/6531840000000, 383305631/2187000000000')
print('rank bound (t/C)(1+delta)^k:', float(T / C) * math.exp(10000 * math.log1p(float(DEL))))
# ---------- Monte Carlo of mixed returns with the seven-polygon set
exec(open('indep_check.py').read().split('# ---------- numpy membership')[1].split('# (2) sumset exclusion')[0])
def in_seventh(W):
    a = 1 - W[:, 0]; b = 1 - W[:, 1]
    return (a > 9 / 50) & (a < 121 / 400) & (b > 1 / 6 - 0.72 * a) & (b < 143 / 2000 - a / 5) & (b < 121 / 1000 - 0.4 * a)
def sample_base(m, kind):     # kind 0: full strip, 2: earlier zero-bit patch, 3: seventh polygon
    out = np.empty((0, 2))
    while len(out) < m:
        Wb = rng.uniform(0.5, 1, size=(8 * m, 2)); ok = in_V(Wb)
        if kind == 2: ok &= in_patch(Wb)
        if kind == 3: ok &= in_seventh(Wb)
        out = np.vstack([out, Wb[ok]])
    return out[:m]
t = float(T); Cf = float(C); k = 10000; dl = float(DEL)
def scores(Wb):
    a = 1 - Wb[:, 0]; b = 1 - Wb[:, 1]; n = Wb.sum(1) - 1.5
    f1 = n / (Cf - a); f2 = 7 * t * n / (t + b)
    logJ = np.maximum(np.log(Cf - a) + k * np.log(f1), np.log(t + b) + k * np.log(f2))
    return np.maximum(f1, f2), logJ
TAGV = {0: (1, 0), 1: (0, 1), 2: (0, 0), 3: (0, 0)}
worst = {}; cnt = {}
for rep in range(48):
    m = 300000
    for kq in range(4):
        Vq = sample_base(m, kq); q = (Vq + np.array(TAGV[kq], float)) / 2
        kr = rep % 4; Vr = sample_base(m, kr); r = (Vr + np.array(TAGV[kr], float)) / 2
        p = np.mod(2 * r - q, 1.0); kind = in_old(p); hit = kind > 0
        if not hit.any(): continue
        Fq, Jq = scores(Vq[hit]); Fr, Jr = scores(Vr[hit])
        rat = Fq / Fr; lj = Jq - Jr
        for kd in (1, 2, 3):
            sel = kind[hit] == kd
            if not sel.any(): continue
            key = (('low', 'UR', 'UL')[kd - 1], ('tag10', 'tag01', 'zero-bit(old patch)', 'zero-bit(7th)')[kq])
            cnt[key] = cnt.get(key, 0) + int(sel.sum())
            v = (float(rat[sel].min()), float(lj[sel].min()))
            worst[key] = (min(worst.get(key, v)[0], v[0]), min(worst.get(key, v)[1], v[1]))
print('mixed returns: count, min maxscore ratio - 1 (need > %.3g), min log(J_q/J_r) (need > %.4f)' % (dl, math.log(2.5)))
for key in sorted(worst): print('   %-32s %9d  %.6g  %.3f' % (str(key), cnt[key], worst[key][0] - 1, worst[key][1]))
