"""Sampled rows for the 0227 wedge, using my true model (classify) of the notched tile plus the sloped cut.
Mixed returns p + e = 2m (mod 1), p in the retained old part (lower tiers, and separately the existing top patch),
e, m new wedge lifts: need Y(e) >= 2 Y(m), Y = base level.  All-new rows e1 + e2 = 2m: tags of e1, e2 equal and the
bases form an ordinary midpoint row."""
import sys, numpy as np
sys.argv = ['flatL_check.py', '11/19', '149981/1900000', 'none']
exec(open('flatL_check.py').read().split("if mode ==")[0].replace('E = 1e-7; XI = 2 * E', 'E = 1e-12; XI = 2 * E'))
Lq = 11 / 19; Dq = 21 / 380; HN = 7481 / 190000; EP = 1e-12; CROPX = Lq / 2 + Dq
Aq = (1 + Lq) / 2; Rq = 149981 / 1900000 - (Lq - .5) / 2 + EP / 2 + HN; ETAq = 1e-8
b_, c_, t_, eta = 62995820000019 / 76000000000000, 191 / 300, 13 / 50, 1e-8
def lower(X1, X2):
    X1 = X1 % 1.0; X2 = X2 % 1.0
    old, new, t1, t2, *_ = classify(X1, X2)
    old = old & (X2 > t_ * (X1 - c_))
    zero = new & (t1 == 0) & (t2 == 0); o01 = new & (t1 == 0) & (t2 == 1)
    new = new & ~(zero & (X1 <= CROPX)) & ~(o01 & (2 * X1 + X2 < 7 / 4 - Lq / 2 + EP / 2 + HN))
    return old | new
def in_patch(X1, X2):                      # existing top patch: lifts (w + k)/2, k in {00, 01, 10}, of the notched shape
    hit = np.zeros(X1.shape, bool)
    for k in ((0, 0), (0, 1), (1, 0)):
        w1 = (2 * X1 - k[0]) % 1.0; w2 = (2 * X2 - k[1]) % 1.0
        ok = (np.floor(2 * X1) % 2 == k[0]) & (np.floor(2 * X2) % 2 == k[1])
        s = w1 - Aq; v = w1 + w2 - 1 - Aq
        hit |= ok & (v > ETAq) & (v < s) & (s < Dq) & (s + v < Rq)
    return hit
def inW(X, Yb): return (X > .5) & (2 * X + Yb < 2 * b_) & (Yb > eta) & (Yb < t_ * (1 + X - 2 * c_))
rng = np.random.default_rng(9)
def sample_new(k):
    out = []
    while sum(len(o) for o in out) < k:
        X = rng.uniform(.5, b_, 4 * k); Yb = rng.uniform(0, .14, 4 * k); ok = inW(X, Yb)
        X, Yb = X[ok], Yb[ok]; tag = rng.integers(0, 3, len(X)); i = (tag == 1).astype(int); j = (tag >= 1).astype(int)   # 0:00, 1:11, 2:01
        keep = (tag != 2) | (Yb > 0.741 * (2 * b_ - 1 - X))
        out.append(np.stack([(X + i) / 2, (Yb + j) / 2, X, Yb, i, j], 1)[keep])
    return np.concatenate(out)[:k]
def lift_info(P):                           # for points that are new lifts: base (X, Y) and tag
    i = (P[:, 0] >= .5).astype(int); j = (P[:, 1] >= .5).astype(int)
    X = 2 * P[:, 0] - i; Yb = 2 * P[:, 1] - j
    ok = inW(X, Yb) & ~((i == 1) & (j == 0)) & ~((i == 0) & (j == 1) & (Yb <= 0.741 * (2 * b_ - 1 - X)))
    return ok, X, Yb, i, j
k = 3_000_000; tot_low = tot_patch = 0; viol_low = viol_patch = 0; minr_low = minr_patch = np.inf
for rep in range(3):
    Mx = sample_new(k); Ex = sample_new(k)
    P = (2 * Mx[:, :2] - Ex[:, :2]) % 1.0
    low = lower(P[:, 0], P[:, 1]); pat = in_patch(P[:, 0], P[:, 1])
    r = (Ex[:, 3] / (Ex[:, 2] - .17)) / (Mx[:, 3] / (Mx[:, 2] - .17))     # perspective ratio Y/(X - 17/100), endpoint over middle
    if low.any(): tot_low += int(low.sum()); minr_low = min(minr_low, float(r[low].min())); viol_low += int((r[low] < 1.0009).sum())
    if pat.any(): tot_patch += int(pat.sum()); minr_patch = min(minr_patch, float(r[pat].min())); viol_patch += int((r[pat] < 1.0009).sum())
print('mixed returns with p in the lower tiers: %d rows, min r(e)/r(m) = %s (need >= 1.0009), violations %d' % (tot_low, minr_low if tot_low else '-', viol_low))
print('mixed returns with p in the existing top patch: %d rows, min ratio %s, violations %d' % (tot_patch, minr_patch if tot_patch else '-', viol_patch))
# all-new rows inside the wedge lifts
E1 = sample_new(k); E2 = sample_new(k); rows = 0; bad = 0
for kk in ((0, 0), (1, 0), (0, 1), (1, 1)):
    Mm = ((E1[:, :2] + E2[:, :2] + np.array(kk)) / 2) % 1.0
    ok, X, Yb, i, j = lift_info(Mm)
    if ok.any():
        rows += int(ok.sum())
        same = (E1[ok, 4] == E2[ok, 4]) & (E1[ok, 5] == E2[ok, 5])
        ordinary = np.isclose(X[ok], (E1[ok, 2] + E2[ok, 2]) / 2) & np.isclose(Yb[ok], (E1[ok, 3] + E2[ok, 3]) / 2)
        bad += int((~(same & ordinary)).sum())
print('all-new rows (two wedge endpoints, wedge middle): %d sampled, rows with unequal endpoint tags or non-ordinary base midpoint: %d' % (rows, bad))
