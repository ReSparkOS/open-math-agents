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

P_ = .17; RHO = 1.0009; l_ = 2 * b_ - 1; s_ = 4043129980003591 / 6441000000000000
def in01(X, Y, rule):
    g1 = X + Y > s_
    g2 = (X >= l_) | (Y * ((1 + X) / 2 - P_) > RHO * (l_ - X) * (X - P_))
    return {'curved': g1 & g2, 'noguard': np.ones(X.shape, bool), 'guard2only': g2, 'guard1only': g1, 'former': Y > 0.741 * (l_ - X)}[rule]
rng = np.random.default_rng(11)
def sample_new(k, rule):
    out = []
    while sum(len(o) for o in out) < k:
        X = rng.uniform(.5, b_, 4 * k); Yb = rng.uniform(0, .14, 4 * k); ok = inW(X, Yb)
        X, Yb = X[ok], Yb[ok]; tag = rng.integers(0, 3, len(X)); i = (tag == 1).astype(int); j = (tag >= 1).astype(int)   # 0:00, 1:11, 2:01
        keep = (tag != 2) | in01(X, Yb, rule)
        out.append(np.stack([(X + i) / 2, (Yb + j) / 2, X, Yb, i, j], 1)[keep])
    return np.concatenate(out)[:k]
def lift_info(P, rule):
    i = (P[:, 0] >= .5).astype(int); j = (P[:, 1] >= .5).astype(int)
    X = 2 * P[:, 0] - i; Yb = 2 * P[:, 1] - j
    ok = inW(X, Yb) & ~((i == 1) & (j == 0)) & ~((i == 0) & (j == 1) & ~in01(X, Yb, rule))
    return ok, X, Yb, i, j
def mixed(Mx, Ex):
    P = (2 * Mx[:, :2] - Ex[:, :2]) % 1.0
    low = lower(P[:, 0], P[:, 1]); pat = in_patch(P[:, 0], P[:, 1])
    r = (Ex[:, 3] / (Ex[:, 2] - P_)) / (Mx[:, 3] / (Mx[:, 2] - P_))
    return low, pat, r, P
TH = 1.0009 * (1 - 1e-12)
def run(rule, reps, k=3_000_000):
    st = {'low': [0, 0, np.inf, None], 'pat': [0, 0, np.inf, None]}
    for rep in range(reps):
        Mx = sample_new(k, rule); Ex = sample_new(k, rule)
        low, pat, r, P = mixed(Mx, Ex)
        for nm, S in (('low', low), ('pat', pat)):
            if S.any():
                d = st[nm]; d[0] += int(S.sum()); d[1] += int((r[S] < TH).sum())
                i0 = np.argmin(np.where(S, r, np.inf))
                if r[i0] < d[2]: d[2] = float(r[i0]); d[3] = (np.round(Mx[i0, 2:6], 4).tolist(), np.round(Ex[i0, 2:6], 4).tolist())
    return st
for rule, reps in (('curved', 4), ('noguard', 1), ('guard2only', 1), ('guard1only', 1)):
    st = run(rule, reps)
    print('[%s] mixed returns, p in lower tiers: %d rows, violations %d, min r(e)/r(m) %.9f, worst (middle X,Y,i,j | endpoint X,Y,i,j) %s' % (rule, st['low'][0], st['low'][1], st['low'][2], st['low'][3]), flush=True)
    print('[%s] mixed returns, p in first patch: %d rows, violations %d, min ratio %.6f' % (rule, st['pat'][0], st['pat'][1], st['pat'][2]), flush=True)
# targeted: endpoint 01 just above the curved boundary, middle near the top edge 2X + Y = 2b at X ~ (1 + X_e)/2
k = 4_000_000; tot = viol = 0; minr = np.inf; worst = None
for rep in range(4):
    Xe = rng.uniform(.5, b_, k)
    bnd = np.maximum(s_ - Xe, np.where(Xe < l_, RHO * (l_ - Xe) * (Xe - P_) / ((1 + Xe) / 2 - P_), 0))
    Ye = bnd + rng.uniform(0, 1, k) ** 3 * 2e-3
    Xm = (1 + Xe) / 2 + rng.uniform(-.02, .02, k); Ym = 2 * b_ - 2 * Xm - rng.uniform(0, 1, k) ** 3 * 2e-2
    tag = rng.integers(0, 3, k); im = (tag == 1).astype(int); jm = (tag >= 1).astype(int)
    ok = inW(Xe, Ye) & in01(Xe, Ye, 'curved') & inW(Xm, Ym) & ((tag != 2) | in01(Xm, Ym, 'curved'))
    Ex = np.stack([Xe / 2, (Ye + 1) / 2, Xe, Ye, 0 * Xe, 0 * Xe + 1], 1)[ok]; Mx = np.stack([(Xm + im) / 2, (Ym + jm) / 2, Xm, Ym, im, jm], 1)[ok]
    low, pat, r, P = mixed(Mx, Ex); S = low | pat
    tot += int(S.sum()); viol += int((r[S] < TH).sum())
    if S.any():
        i0 = np.argmin(np.where(S, r, np.inf))
        if r[i0] < minr: minr = float(r[i0]); worst = (Mx[i0, 2:6].round(5).tolist(), Ex[i0, 2:6].round(5).tolist(), P[i0].round(5).tolist())
print('[curved, targeted at the guard] %d mixed returns with p old, violations %d, min r(e)/r(m) %.12f, worst (middle | endpoint | p) %s' % (tot, viol, minr, worst), flush=True)
# all-new rows
for rule in ('curved',):
    E1 = sample_new(3_000_000, rule); E2 = sample_new(3_000_000, rule); rows = bad = 0
    for kk in ((0, 0), (1, 0), (0, 1), (1, 1)):
        Mm = ((E1[:, :2] + E2[:, :2] + np.array(kk)) / 2) % 1.0
        ok, X, Yb, i, j = lift_info(Mm, rule)
        if ok.any():
            rows += int(ok.sum())
            same = (E1[ok, 4] == E2[ok, 4]) & (E1[ok, 5] == E2[ok, 5])
            ordinary = np.isclose(X[ok], (E1[ok, 2] + E2[ok, 2]) / 2) & np.isclose(Yb[ok], (E1[ok, 3] + E2[ok, 3]) / 2)
            bad += int((~(same & ordinary)).sum())
    print('[%s] all-new rows: %d sampled, unequal tags or non-ordinary base midpoint: %d' % (rule, rows, bad), flush=True)
# ChatGPT's counterexample without the guard: base middle (13/16, 1/32), endpoint (9/16, 1/64) on tag 01
Xm, Ym, Xe, Ye = 13 / 16, 1 / 32, 9 / 16, 1 / 64
p = np.array([[(Xm - Xe / 2) % 1.0, (Ym - (Ye + 1) / 2) % 1.0]])
print('counterexample: W(middle) %s W(endpoint) %s ; endpoint in curved 01 region %s ; p = %s old (lower) %s ; r(e)/r(m) = %.6f' % (
    bool(inW(np.array([Xm]), np.array([Ym]))[0]), bool(inW(np.array([Xe]), np.array([Ye]))[0]), bool(in01(np.array([Xe]), np.array([Ye]), 'curved')[0]),
    p[0].tolist(), bool(lower(p[:, 0], p[:, 1])[0]), (Ye / (Xe - P_)) / (Ym / (Xm - P_))))
