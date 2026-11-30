"""Independent check of the paired-slant tile (board 0167), written from the Lean definitions
SlantCutOld / SlantCutGeometry / SlantCutTile at commit 626ab96:
  cut c = 191/160, L = 49/80, n = w1+w2-111/80, A = 67/112, B = 123/112.
  tau(s) = (1/256)(11/20 + (9/4)(c - s)).
  old: lower x1>1/2, A<s<B ; right x1>1/2, x2<1/2-tau(s), s>B+e ; left x1<1/2, x2>1/2, s>B+e, 2x1+x2 > 3/2+e-tau(s).
  strip: eta<n<H=453/1120, a<1/2, (n<h or b0+g(n-h)<a), lowGuard (K<n or n C0 < (C0-a) z or (z>h and n(C0-E')<(C0-a)z)),
         z = D+2n, E' = b0+g(z-h), C0 = 779/1280, b0 = 16581/163840, g = 1015/1024.
  zero patch: (1+t)(C-a) U(a/2) < n (C-a/2), C = C0+u, U(x) = min{L-x, H, max(h, h+(x-b0)/g)}.
Checks: exact old area + exact-in-a new-part integral; row tests with root scores at the interior pole; old rows with the
EHPS height; peeling on small grids."""
import sys, math, itertools, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc

L_ = F(49, 80); d_ = F(17, 56); v_ = F(107, 1120)
A_ = F(67, 112); B_ = F(123, 112); c_ = F(191, 160)
h_ = L_ - d_; T_ = B_ - 1; D_ = F(1, 2) - h_; H_ = h_ + v_; K_ = (H_ - D_) / 2
xi = F(1, 256); C0_ = L_ - xi; b0_ = F(16581, 163840); g_ = F(1015, 1024)
assert b0_ == T_ + xi * (F(11, 20) + F(9, 4) * (c_ - B_)) and g_ == 1 - F(9, 4) * xi
assert (h_, H_, K_, D_, C0_) == (F(173, 560), F(453, 1120), F(239, 2240), F(107, 560), F(779, 1280))
EPS = ETA = U = TAU = 1e-7
Af, Bf, cf, Lf, hf, Tf, Df, Hf, Kf, C0f, b0f, gf, xif = map(float, (A_, B_, c_, L_, h_, T_, D_, H_, K_, C0_, b0_, g_, xi))
Cf = C0f + U

def tau(s): return xif * (11 / 20 + 2.25 * (cf - s))

def guard_hi(n):
    z = Df + 2 * n
    E = np.where(z > hf, b0f + gf * (z - hf), 0.0)
    return np.where(n > Kf, np.inf, C0f - n * (C0f - E) / z)

def in_S(a, b, n):
    sh = (n < hf) | (b0f + gf * (n - hf) < a)
    return (a > 0) & (a < .5) & (b > 0) & (n > ETA) & (n < Hf) & sh & (a < guard_hi(n))

def Uf(x): return np.minimum.reduce([Lf - x, np.full(np.shape(x), Hf), np.maximum(hf, hf + (x - b0f) / gf)])

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) |
                      ((X1 > .5) & (X2 < .5 - tau(s)) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (2 * X1 + X2 > 1.5 + EPS - tau(s))))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    S = in_S(a, b, n)
    odd = S & (t1 != t2)
    zero = S & (t1 == 0) & (t2 == 0) & (n * (Cf - a / 2) > (1 + TAU) * (Cf - a) * Uf(a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

# ---------- area ----------
def old_area():
    half = F(1, 2); k = F(9, 4) * xi; base = F(11, 20) * xi + k * c_
    polys = (cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_)]),
             cc.region([(1, 0, half), (k, k - 1, -half + base), (1, 1, B_), (-1, -1, -c_)]),
             cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2 - k, 1 - k, F(3, 2) - base)]))
    return sum(cc.area(p) for p in polys), (F(1, 4) - (A_ - half) ** 2) / 2 + (c_ - 1) / 2

def measure_pos(alpha, beta, gamma, l, r):
    """measure of {a in (l,r): alpha a^2 + beta a + gamma > 0}, vectorised (alpha may be 0)"""
    l = np.asarray(l, float); r = np.asarray(r, float)
    with np.errstate(all='ignore'):
        disc = beta ** 2 - 4 * alpha * gamma
        sq = np.sqrt(np.clip(disc, 0, None))
        quad = np.abs(alpha) > 1e-300
        r1 = np.where(quad, (-beta - sq) / (2 * alpha), np.where(np.abs(beta) > 0, -gamma / beta, np.nan))
        r2 = np.where(quad, (-beta + sq) / (2 * alpha), np.nan)
        r1 = np.where(quad & (disc < 0), np.nan, r1); r2 = np.where(quad & (disc < 0), np.nan, r2)
    pts = [l, r]
    for rr in (r1, r2):
        pts.append(np.where(np.isfinite(rr), np.clip(rr, l, np.maximum(l, r)), l))
    P = np.sort(np.stack(pts), axis=0)
    tot = np.zeros_like(l)
    for i in range(3):
        lo, hi = P[i], P[i + 1]; mid = (lo + hi) / 2
        val = alpha * mid ** 2 + beta * mid + gamma
        tot += np.where((hi > lo) & (val > 0), hi - lo, 0.0)
    return tot

def new_area(m):
    n = (np.arange(m) + .5) * (Hf / m)
    lo = np.where(n < hf, 0.0, b0f + gf * (n - hf))
    hi = np.minimum.reduce([np.full(m, .5), Lf - n, guard_hi(n)])
    Smeas = np.clip(hi - lo, 0, None)
    C = C0f
    # pieces of U(a/2) in a:  [0,2b0]: h ; [2b0, 2(b0+g v)]: h+(a/2-b0)/g ; [2(b0+gv), 2(L-H)]: H ; [2(L-H), 1/2]: L-a/2
    a1, a2, a3 = 2 * b0f, 2 * (b0f + gf * (Hf - hf)), 2 * (Lf - Hf)
    assert a1 < a2 < a3 < .5
    Z = np.zeros(m)
    def piece(pl, ph, alpha, beta, gamma):
        l = np.maximum(lo, pl); r = np.minimum(hi, ph)
        return measure_pos(alpha, beta, gamma, l, np.maximum(l, r))
    one = np.ones(m)
    # G(a) = n(C - a/2) - (C - a) U
    Z += piece(0.0, a1, 0 * one, (-n / 2 + hf), n * C - C * hf)                     # U = h
    kk = 1 / (2 * gf); c0 = hf - b0f / gf                                              # U = c0 + kk a
    Z += piece(a1, a2, kk * one, (-n / 2 - C * kk + c0), n * C - C * c0)
    Z += piece(a2, a3, 0 * one, (-n / 2 + Hf), n * C - C * Hf)                      # U = H
    Z += piece(a3, .5, -0.5 * one, (-n / 2 + C / 2 + Lf), n * C - C * Lf)           # U = L - a/2
    # check of the piece formulas against direct evaluation on random points
    return float(Smeas.sum() * Hf / m), float(Z.sum() * Hf / m)

def piece_selftest(rng):
    a = rng.uniform(0, .5, 200000); n = rng.uniform(0, Hf, 200000); C = C0f
    G = n * (C - a / 2) - (C - a) * Uf(a / 2)
    a1, a2, a3 = 2 * b0f, 2 * (b0f + gf * (Hf - hf)), 2 * (Lf - Hf)
    kk = 1 / (2 * gf); c0 = hf - b0f / gf
    G2 = np.select([a < a1, a < a2, a < a3, True],
                   [(-n / 2 + hf) * a + n * C - C * hf,
                    kk * a * a + (-n / 2 - C * kk + c0) * a + n * C - C * c0,
                    (-n / 2 + Hf) * a + n * C - C * Hf,
                    -0.5 * a * a + (-n / 2 + C / 2 + Lf) * a + n * C - C * Lf])
    return float(np.max(np.abs(G - G2)))

# ---------- rows ----------
def sample_new(rng, k, bias=None):
    out = []; got = 0
    while got < k:
        m = 4 * k
        aa = rng.uniform(0, .5, m); nn = rng.uniform(0, Hf, m)
        if bias == 'K': nn = rng.uniform(Kf - 0.01, Kf + 0.01, m); aa = rng.uniform(0.3, .5, m)
        if bias == 'edge': nn = rng.uniform(0, Kf, m); aa = rng.uniform(0.45, .5, m)
        if bias == 'shoulder': nn = rng.uniform(hf, Hf, m); aa = rng.uniform(0.09, 0.25, m)
        if bias == 'zero-edge': aa = rng.uniform(0.38, .5, m); nn = rng.uniform(0.05, Hf, m)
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
    E = sample_new(rng, k); Fq = sample_new(rng, k); bad = 0; ok = 0
    _, _, te1, te2, we1, we2, *_ = classify(E[:, 0], E[:, 1]); _, _, tf1, tf2, wf1, wf2, *_ = classify(Fq[:, 0], Fq[:, 1])
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((E + Fq) / 2 + np.array([k1, k2]), 1.0); _, new, ty1, ty2, wy1, wy2, *_ = classify(Y[:, 0], Y[:, 1])
        good = (te1 == tf1) & (te2 == tf2) & (np.abs(we1 + wf1 - 2 * wy1) < 1e-12) & (np.abs(we2 + wf2 - 2 * wy2) < 1e-12)
        bad += int((new & ~good).sum()); ok += int((new & good).sum())
    return bad, ok

def old_rows(rng, k, eps):
    W = 24 / eps ** 2
    def f(X): return W * (X[:, 0] + X[:, 1]) ** 2 + 6 * np.where(X[:, 0] < .5, X[:, 0] ** 2, (X[:, 0] - .5) ** 2)
    global EPS
    saved = EPS; EPS = eps
    Pp, Qq = sample_old(rng, k), sample_old(rng, k); worst = np.inf; rows = 0
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0); old, *_ = classify(Y[:, 0], Y[:, 1])
        dist = ((Pp - Qq) ** 2).sum(1); m = old & (dist > 0)
        if m.sum():
            gain = f(Pp[m]) + f(Qq[m]) - 2 * f(Y[m]) - dist[m]; rows += int(m.sum()); worst = min(worst, gain.min())
    EPS = saved
    return rows, worst

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        oa, of = old_area(); print('old polygons exact %s = %.12f (unslanted formula %s)' % (oa, float(oa), of))
        print('piece self-test max |G - G_pieces| = %.2e' % piece_selftest(np.random.default_rng(1)))
        for m in (1_000_000, 4_000_000):
            S, Z = new_area(m); tot = float(oa) + (2 * S + Z) / 4
            print('n-grid %d: S %.12f Z %.12f AREA %.11f coefficient %.9f' % (m, S, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
        print('claimed: fixed trimmed tile area in [0.29625625078, 0.29625628328]')
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        for b, eb in ((None, None), ('K', None), ('edge', None), ('shoulder', None), (None, 'zero-edge'), ('zero-edge', 'zero-edge')):
            print('mixed returns, middles %-9s endpoints %-9s:' % (b or 'uniform', eb or 'uniform'), mixed(rng, k, b, eb)); sys.stdout.flush()
        print('new middle between two old points: %d' % two_old(rng, k))
        print('new-new-new: %d violations, %d base-midpoint rows' % three_new(rng, k))
        for eps in (1e-2, 1e-3):
            rows, worst = old_rows(rng, k, eps)
            print('old rows at eps=%g: %d rows, minimum slack %.4g%s' % (eps, rows, worst, '' if worst >= 0 else '  VIOLATION'))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); Kc, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(Kc.sum()), 'PEELS' if not Kc.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
