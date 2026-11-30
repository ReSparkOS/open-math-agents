"""Independent check of the three-support tile (board 0171), written from the Lean definitions
ThreeSupportOld / ThreeSupportGeometry / ThreeSupportTile at commit 6080fc93:
  c = 31/26, L = 8/13, n = w1+w2-18/13, A = 25/42, B = 23/21, h = 167/546, H = 110/273, K = 19/182, D = 53/273,
  C0 = 771/1274 (= L - 1/98).
  tau(s) = min_i (1/98)(alpha_i + 2 beta_i (c - s))      (three supporting lines)
  left(z) = min_i (b_i + g_i (z - h)),  shoulder(x) = max(h, max_i (h + (x - b_i)/g_i)),  roof(x) = min(L-x, H, shoulder(x))
  old: lower x1>1/2, A<s<B ; right x1>1/2, x2<1/2-tau(s), s>B+e ; left x1<1/2, x2>1/2, s>B+e, 2x1+x2>3/2+e-tau(s)
  strip: eta<n<H, a<1/2, (n<h or left(n)<a), lowGuard (K<n or n C0<(C0-a)z or (h<z and n(C0-left(z))<(C0-a)z)), z=D+2n
  zero patch: (1+t) roof(a/2) (C-a) < n (C-a/2), C = C0+u."""
import sys, math, itertools, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../slant')
import corner_check as cc
from slant_check import measure_pos

c_ = F(31, 26); L_ = F(8, 13); A_ = F(25, 42); B_ = F(23, 21); h_ = F(167, 546); H_ = F(110, 273)
K_ = F(19, 182); D_ = F(53, 273); xi = F(1, 98); C0_ = L_ - xi
d_ = F(13, 42)
assert A_ == F(3, 4) - d_ / 2 and B_ == A_ + F(1, 2) and h_ == L_ - d_ and D_ == F(1, 2) - h_ and K_ == (H_ - D_) / 2 and C0_ == F(771, 1274)
assert 3 - 2 * c_ == L_
TL = [(F(25188265, 49970761), F(98332416, 49970761)), (F(21039761, 38427601), F(43703296, 38427601)), (F(1241125, 2076481), F(1536444, 2076481))]
SL = [(F(1532016631, 14691403734), F(47963977, 49970761)), (F(388181893, 3765904898), F(37535697, 38427601)), (F(62759695, 610485414), F(2045125, 2076481))]
EPS = ETA = U = TAU = 1e-7
Af, Bf, cf, Lf, hf, Hf, Kf, Df, C0f = map(float, (A_, B_, c_, L_, h_, H_, K_, D_, C0_))
Cf = C0f + U
TLf = [(float(a), float(b)) for a, b in TL]; SLf = [(float(b), float(g)) for b, g in SL]

def tau(s): return np.minimum.reduce([(al + 2 * be * (cf - s)) / 98 for al, be in TLf])
def left(z): return np.minimum.reduce([b + g * (z - hf) for b, g in SLf])
def shoulder(x): return np.maximum.reduce([np.full(np.shape(x), hf)] + [hf + (x - b) / g for b, g in SLf])
def roof(x): return np.minimum.reduce([Lf - x, np.full(np.shape(x), Hf), shoulder(x)])

def guard_hi(n):
    z = Df + 2 * n
    E = np.where(z > hf, left(z), 0.0)
    return np.where(n > Kf, np.inf, C0f - n * (C0f - E) / z)

def in_S(a, b, n):
    sh = (n < hf) | (left(n) < a)
    return (a > 0) & (a < .5) & (b > 0) & (n > ETA) & (n < Hf) & sh & (a < guard_hi(n))

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) |
                      ((X1 > .5) & (X2 < .5 - tau(s)) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (2 * X1 + X2 > 1.5 + EPS - tau(s))))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    S = in_S(a, b, n)
    odd = S & (t1 != t2)
    zero = S & (t1 == 0) & (t2 == 0) & (n * (Cf - a / 2) > (1 + TAU) * (Cf - a) * roof(a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

def old_area_levels(m=2_000_000):
    """old area by exact lower polygon + level integration of the upper cross-sections"""
    half = F(1, 2)
    low = cc.area(cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_)]))
    s = Bf + (np.arange(m) + .5) * ((cf - Bf) / m); t = tau(s)
    right = np.clip(np.minimum(.5 - t, s - .5) - (s - 1), 0, None)
    leftw = np.clip(.5 - np.maximum(s - 1, 1.5 - t - s), 0, None)
    return float(low) + float((right + leftw).sum() * (cf - Bf) / m), (F(1, 4) - (A_ - half) ** 2) / 2 + (c_ - 1) / 2, float(np.max(np.abs(right + leftw - .5)))

def roof_pieces():
    """affine pieces (x0, x1, p, q) of roof(x) = p + q x on (0, 1/4)"""
    lines = [(hf, 0.0), (Hf, 0.0), (Lf, -1.0)] + [(hf - b / g, 1 / g) for b, g in SLf]
    br = {0.0, 0.25}
    for (p1, q1), (p2, q2) in itertools.combinations(lines, 2):
        if q1 != q2:
            x = (p2 - p1) / (q1 - q2)
            if 0 < x < .25: br.add(x)
    br = sorted(br); out = []
    for x0, x1 in zip(br, br[1:]):
        xm = (x0 + x1) / 2; r = float(roof(np.array([xm]))[0])
        cand = [(p, q) for p, q in lines if abs(p + q * xm - r) < 1e-12]
        out.append((x0, x1) + cand[0])
    return out

def new_area(m):
    n = (np.arange(m) + .5) * (Hf / m)
    lo = np.where(n < hf, 0.0, left(n))
    hi = np.minimum.reduce([np.full(m, .5), Lf - n, guard_hi(n)])
    Smeas = np.clip(hi - lo, 0, None)
    C = C0f; Z = np.zeros(m); one = np.ones(m)
    for x0, x1, p, q in roof_pieces():           # pieces in a = 2x
        l = np.maximum(lo, 2 * x0); r = np.minimum(hi, 2 * x1)
        Z += measure_pos(q / 2 * one, -n / 2 - C * q / 2 + p, n * C - C * p, l, np.maximum(l, r))
    return float(Smeas.sum() * Hf / m), float(Z.sum() * Hf / m)

def piece_selftest(rng):
    a = rng.uniform(0, .5, 400000); worst = 0.0
    for x0, x1, p, q in roof_pieces():
        m = (a / 2 >= x0) & (a / 2 < x1)
        worst = max(worst, float(np.max(np.abs(roof(a[m] / 2) - (p + q * a[m] / 2)), initial=0)))
    return worst

# ---- rows (same tests as slant_check) ----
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
        oa, of, dev = old_area_levels(); print('old area by levels %.12f ; unslanted formula %s = %.12f ; max |upper width - 1/2| = %.1e' % (oa, of, float(of), dev))
        print('roof pieces:', [(round(x0, 6), round(x1, 6), round(p, 6), round(q, 6)) for x0, x1, p, q in roof_pieces()])
        print('piece self-test %.1e' % piece_selftest(np.random.default_rng(2)))
        for m in (1_000_000, 4_000_000):
            S, Z = new_area(m); tot = float(of) + (2 * S + Z) / 4
            print('n-grid %d: S %.12f Z %.12f AREA %.11f coefficient %.9f' % (m, S, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
        print('witness (88 trapezoids) area 0.2962719907602725 -> 2.649532678')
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
            assert q % 2 == 0, 'cc.peel expects an even grid'
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); Kc, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(Kc.sum()), 'PEELS' if not Kc.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
