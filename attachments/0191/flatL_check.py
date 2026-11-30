"""Parameterized independent model of the flat-wall family (board 0190, Nonuniform-shoulders-on-the-flat-family.md):
A=L, T=L-1/2, h=3T, V=1-3L/2, H=h+V, B=L+1/2, c=(3-L)/2; displacement y: lower old keeps x-1/2+(s-A)>y;
roof U(a)=min(L-a, H, max(h, h+a-a0)), a0=T+xi-y; constant wall xi=2e on the upper polygons; zero tag iff
(1+e)U(a/2)(C-a)<n(C-a/2), C=L-e.  usage: flatL_check.py L_num/L_den y_num/y_den mode [args]  (modes: area sumset rows peel)"""
import sys, math, time, itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc
L_ = F(sys.argv[1]); Y_ = F(sys.argv[2]); mode = sys.argv[3]
T_ = L_ - F(1, 2); h_ = 3 * T_; V_ = 1 - 3 * L_ / 2; H_ = h_ + V_; A_ = L_; B_ = L_ + F(1, 2); c_ = (3 - L_) / 2
assert 3 - 2 * c_ == L_ and c_ == B_ + V_
E = 1e-7; XI = 2 * E
Lf, Tf, hf, Vf, Hf, Af, Bf, cf, Yf = map(float, (L_, T_, h_, V_, H_, A_, B_, c_, Y_))
a0f = Tf + XI - Yf; Cf = Lf - E; n0f = float(2 * c_ - 1)
def U(a, a0=None):
    a = np.asarray(a, float); a0 = a0f if a0 is None else a0
    return np.minimum.reduce([Lf - a, np.full(a.shape, Hf), np.maximum(hf, hf + a - a0)])
def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf) & ((X1 - .5) + (s - Af) > Yf)) |
                      ((X1 > .5) & (s > Bf + E) & (X2 < .5 - XI)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + E) & (2 * X1 + X2 > 1.5 + E - XI)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = w1 + w2 - n0f
    S = (a > 0) & (a < .5) & (b > 0) & (n > E) & (n < U(a))
    odd = S & (t1 != t2)
    zero = S & (t1 == 0) & (t2 == 0) & ((1 + E) * U(a / 2) * (Cf - a) < n * (Cf - a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s
def area():
    oldA = (F(1, 4) - T_ ** 2) / 2 + (1 - L_) / 4 - Y_ ** 2 / 2 if Y_ <= T_ else None
    a0 = float(T_ - Y_)
    m = 4_000_000; x = (np.arange(m) + .5) * (.5 / m)
    Ue = lambda t: np.minimum.reduce([Lf - t, np.full(np.shape(t), Hf), np.maximum(hf, hf + t - a0)])
    I = float(Ue(x).sum() * .5 / m)
    Z = float(np.clip(Ue(x) - Ue(x / 2) * (Lf - x) / (Lf - x / 2), 0, None).sum() * .5 / m)
    return oldA, I, Z, float(oldA) + (2 * I + Z) / 4
# --- sampled rows (same tests as flat_check) ---
def sample_new(rng, k, bias=None):
    out = []; got = 0
    while got < k:
        m = 4 * k
        aa = rng.uniform(0, .5, m); nn = rng.uniform(0, Hf, m)
        if bias == 'shoulder': aa = rng.uniform(a0f - .01, Lf - Hf + .01, m); nn = rng.uniform(hf - .02, Hf, m)
        if bias == 'edge': aa = rng.uniform(.4, .5, m); nn = rng.uniform(0, .2, m)
        if bias == 'low': nn = rng.uniform(0, .08, m)
        bb = Lf - aa - nn; tag = rng.integers(0, 3, m)
        t1 = (tag == 1).astype(float); t2 = (tag == 2).astype(float); ok = bb > 0
        X1 = ((1 - aa + t1) / 2)[ok]; X2 = ((1 - bb + t2) / 2)[ok]
        _, new, *_ = classify(X1, X2); out.append(np.stack([X1[new], X2[new]], 1)); got += new.sum()
    return np.concatenate(out)[:k]
def sample_old(rng, k):
    o = []; g = 0
    while g < k:
        X = rng.uniform(0, 1, (4 * k, 2)); old, *_ = classify(X[:, 0], X[:, 1]); o.append(X[old]); g += old.sum()
    return np.concatenate(o)[:k]
def mixed(rng, k, bias=None, ebias=None):
    Mx = sample_new(rng, k, bias); Ex = sample_new(rng, k, ebias)
    Pp = np.mod(2 * Mx - Ex, 1.0); old, *_ = classify(Pp[:, 0], Pp[:, 1]); Mx, Ex, Pp = Mx[old], Ex[old], Pp[old]
    _, _, tm1, tm2, _, _, am, bm, nm, rm, _ = classify(Mx[:, 0], Mx[:, 1])
    _, _, te1, te2, _, _, ae, be, ne, re_, _ = classify(Ex[:, 0], Ex[:, 1])
    sp = Pp[:, 0] + Pp[:, 1]; ratio = re_ / rm; z = (te1 == 0) & (te2 == 0); out = {}
    for name, msk in (('lower', ~z & (sp < Bf)), ('upper', ~z & (sp > Bf)), ('zero-endpoint', z)):
        if msk.sum():
            i = np.argmin(ratio[msk]); out[name] = (int(msk.sum()), round(float(ratio[msk][i]), 6),
                                                   'n_m=%.4f a_m=%.4f n_e=%.4f a_e=%.4f' % (nm[msk][i], am[msk][i], ne[msk][i], ae[msk][i]))
        else: out[name] = (0, None)
    return out
def two_old(rng, k):
    Pp, Qq = sample_old(rng, k), sample_old(rng, k); bad = 0
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0); _, new, *_ = classify(Y[:, 0], Y[:, 1]); bad += int(new.sum())
    return bad
def three_new(rng, k):
    Ee = sample_new(rng, k); Fq = sample_new(rng, k); bad = 0; ok = 0
    _, _, te1, te2, we1, we2, *_ = classify(Ee[:, 0], Ee[:, 1]); _, _, tf1, tf2, wf1, wf2, *_ = classify(Fq[:, 0], Fq[:, 1])
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Ee + Fq) / 2 + np.array([k1, k2]), 1.0); _, new, ty1, ty2, wy1, wy2, *_ = classify(Y[:, 0], Y[:, 1])
        good = (te1 == tf1) & (te2 == tf2) & (np.abs(we1 + wf1 - 2 * wy1) < 1e-12) & (np.abs(we2 + wf2 - 2 * wy2) < 1e-12)
        bad += int((new & ~good).sum()); ok += int((new & good).sum())
    return bad, ok
def old_rows(rng, k, eps):
    W = 24 / eps ** 2
    def f(X): return W * (X[:, 0] + X[:, 1]) ** 2 + 6 * np.where(X[:, 0] < .5, X[:, 0] ** 2, (X[:, 0] - .5) ** 2)
    global E
    saved = E; E = eps
    Pp, Qq = sample_old(rng, k), sample_old(rng, k); worst = np.inf; rows = 0
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0); old, *_ = classify(Y[:, 0], Y[:, 1])
        dist = ((Pp - Qq) ** 2).sum(1); m = old & (dist > 0)
        if m.sum():
            gain = f(Pp[m]) + f(Qq[m]) - 2 * f(Y[m]) - dist[m]; rows += int(m.sum()); worst = min(worst, gain.min())
    E = saved
    return rows, worst
def sumset(cut=True):
    half = F(1, 2)
    low = [(1, 0, half), (1, 1, A_), (-1, -1, -B_)] + ([(2, 1, Y_ + half + A_)] if cut else [])
    pieces = [cc.region(low), cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
              cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])]
    def hull(pts):
        pts = sorted(set(pts))
        def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lo, up = [], []
        for p in pts:
            while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
            lo.append(p)
        for p in reversed(pts):
            while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
            up.append(p)
        return lo[:-1] + up[:-1]
    sums = [hull([(x[0] + y[0], x[1] + y[1]) for x in P1 for y in P2]) for P1, P2 in itertools.combinations_with_replacement(pieces, 2)]
    n0 = 2 * c_ - 1; a0 = T_ - Y_
    common = [(0, -1, -1), (1, 1, n0)]
    reg = {'flat': common + [(1, 0, 1 - a0), (-1, 0, -1), (-1, -1, -(n0 + h_))],
           'shoulder': common + [(1, 0, 1 - a0 - V_), (-1, 0, -(1 - a0)), (-2, -1, -(n0 + h_ + 1 - a0))],
           'top': common + [(1, 0, 1 - (L_ - H_)), (-1, 0, -(1 - a0 - V_)), (-1, -1, -(n0 + H_))],
           'edge': common + [(1, 0, half), (-1, 0, -(1 - (L_ - H_)))]}
    bad = []; tot = F(0)
    for qi, Q in enumerate(sums):
        for kk in itertools.product((0, 1), repeat=2):
            Qk = [(x - kk[0], y - kk[1]) for x, y in Q]
            for name, hp in reg.items():
                poly = Qk
                for a_, b_, k_ in hp:
                    poly = cc.clip(poly, a_, b_, k_)
                    if not poly: break
                if poly:
                    ar = cc.area(poly)
                    if ar > 0: bad.append((qi, kk, name, float(ar))); tot += ar
    return bad, tot
if __name__ == '__main__':
    print('L=%s y=%s: T=%s h=%s V=%s H=%s A=%s B=%s c=%s a0=T-y=%s' % (L_, Y_, T_, h_, V_, H_, A_, B_, c_, T_ - Y_))
    if mode == 'area':
        oldA, I, Z, tot = area()
        print('old (limit) %s = %.12f ; I %.12f ; Z %.12f ; LIMIT AREA %.12f coefficient %.9f' % (oldA, float(oldA), I, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
    elif mode == 'sumset':
        for cut in (True, False):
            bad, tot = sumset(cut); print('%s: overlapping cases %d, total overlap area %.3e' % ('with cut' if cut else 'NO cut', len(bad), float(tot)))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[4])); k = int(float(sys.argv[5])); t0 = time.time()
        for b, eb in ((None, None), ('low', None), ('edge', None), ('shoulder', None), (None, 'shoulder'), ('shoulder', 'shoulder'), ('low', 'shoulder')):
            print('mixed returns, middles %-9s endpoints %-9s:' % (b or 'uniform', eb or 'uniform'), mixed(rng, k, b, eb)); sys.stdout.flush()
        print('new middle between two old points: %d' % two_old(rng, k))
        print('new-new-new: %d violations, %d base-midpoint rows' % three_new(rng, k))
        for eps in (1e-2, 1e-3):
            rows, worst = old_rows(rng, k, eps)
            print('old rows at eps=%g: %d rows, minimum slack %.4g%s' % (eps, rows, worst, '' if worst >= 0 else '  VIOLATION'))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[4:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); Kc, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(Kc.sum()), 'PEELS' if not Kc.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
