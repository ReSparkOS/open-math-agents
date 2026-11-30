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

k = 3_000_000; stats = {}
for rep in range(6):
    Mx = sample_new(k); Ex = sample_new(k)
    P = (2 * Mx[:, :2] - Ex[:, :2]) % 1.0
    low = lower(P[:, 0], P[:, 1]); pat = in_patch(P[:, 0], P[:, 1])
    r = (Ex[:, 3] / (Ex[:, 2] - .17)) / (Mx[:, 3] / (Mx[:, 2] - .17))
    vert = Ex[:, 3] / Mx[:, 3]                       # old vertical test needs >= 2
    for name, S in (('lower', low), ('patch', pat)):
        exc = S & (vert < 2)
        d = stats.setdefault(name, [0, 0, np.inf, np.inf, None])
        d[0] += int(S.sum()); d[1] += int(exc.sum())
        if exc.any():
            i0 = np.argmin(np.where(exc, r, np.inf))
            if r[i0] < d[2]:
                d[2] = float(r[i0]); d[4] = (tuple(np.round(Mx[i0, [2, 3, 4, 5]], 4)), tuple(np.round(Ex[i0, [2, 3, 4, 5]], 4)), tuple(np.round(P[i0], 4)))
            d[3] = min(d[3], float(vert[exc].min()))
for name, d in stats.items():
    print('%s: %d mixed returns; %d exceptional (Y(e) < 2 Y(m)); min r(e)/r(m) on them %s; min Y(e)/Y(m) on them %s' % (name, d[0], d[1], d[2], d[3]))
    print('   worst exceptional row: middle (X, Y, i, j), endpoint (X, Y, i, j), old point p:', d[4])
