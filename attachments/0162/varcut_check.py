"""Independent check of the variable-cut family of board 0161 at d=17/56, L=49/80, v=107/1120, from its definition note.
A = 3/4-d/2, B = A+1/2, c = (3-L)/2, h = L-d, T = B-1, D = 1/2-h, H = h+v, K = (H-D)/2.
Old polygons: EHPS cases with A, B, cut c, slant 3/2.  Bases (a,b), 0<a<1/2, b>0, n = L-a-b.
S (tags 10, 01): 0<n<H, n<max(h, h+a-T), and if n<K: n(L-E) < (L-a) z with z = D+2n, E = 0 (z<h) or max(0, T+z-h) (z>=h).
Z (tag 00) inside S: n(C-a/2) > (1+t)(C-a) R(a), R(a) = min{H, max(h, h+a/2-T)}.
Checks: exact old area + integral of 2*1_S + 1_Z; row tests with root scores; old rows with the EHPS height; peeling."""
import sys, math, itertools, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc

d_, L_, v_ = F(17, 56), F(49, 80), F(107, 1120)
A_ = F(3, 4) - d_ / 2; B_ = A_ + F(1, 2); c_ = (3 - L_) / 2
h_ = L_ - d_; T_ = B_ - 1; D_ = F(1, 2) - h_; H_ = h_ + v_; K_ = (H_ - D_) / 2
EPS = ETA = U = TAU = 1e-7
Af, Bf, cf, Lf, hf, Tf, Df, Hf, Kf = map(float, (A_, B_, c_, L_, h_, T_, D_, H_, K_))
Cf = Lf + U

def in_S(a, b, n, Lc=None):
    Lc = Lf if Lc is None else Lc
    z = Df + 2 * n
    E = np.where(z < hf, 0.0, np.maximum(0.0, Tf + z - hf))
    corner_ok = (n >= Kf) | (n * (Lc - E) < (Lc - a) * z)
    return (a > 0) & (a < .5) & (b > 0) & (n > ETA) & (n < Hf) & (n < np.maximum(hf, hf + a - Tf)) & corner_ok

def R(a): return np.minimum(Hf, np.maximum(hf, hf + a / 2 - Tf))

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) | ((X1 > .5) & (X2 < .5) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (s + X1 > 1.5 + EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    S = in_S(a, b, n)
    odd = S & (t1 != t2)
    zero = S & (t1 == 0) & (t2 == 0) & (n * (Cf - a / 2) > (1 + TAU) * (Cf - a) * R(a))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

def area(M=6000):
    half = F(1, 2)
    old = sum(cc.area(p) for p in (
        cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_)]),
        cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
        cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])))
    old_formula = (F(1, 4) - (A_ - half) ** 2) / 2 + (c_ - 1) / 2
    # midpoint rule in (a, n) on an M x M' grid, refined twice for a convergence estimate
    res = []
    for m in (M, 2 * M):
        a = (np.arange(m) + .5) * (0.5 / m); n = (np.arange(2 * m) + .5) * (Hf / (2 * m))
        Ag, Ng = np.meshgrid(a, n, indexing='ij'); Bg = Lf - Ag - Ng
        S = in_S(Ag, Bg, Ng, Lc=Lf)
        Z = S & (Ng * (Lf - Ag / 2) > (Lf - Ag) * R(Ag))
        cell = (0.5 / m) * (Hf / (2 * m))
        res.append(float((2 * S.sum() + Z.sum()) * cell / 4))
    return old, old_formula, res

def sample_new(rng, k, bias=None):
    out = []; got = 0
    while got < k:
        m = 4 * k
        aa = rng.uniform(0, .5, m); nn = rng.uniform(0, Hf, m)
        if bias == 'switch': nn = rng.uniform(33 / 560 - 0.01, 33 / 560 + 0.01, m)
        if bias == 'K': nn = rng.uniform(Kf - 0.01, Kf + 0.01, m); aa = rng.uniform(0.3, .5, m)
        if bias == 'edge': nn = rng.uniform(0, Kf, m); aa = rng.uniform(0.45, .5, m)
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

def mixed(rng, k, bias=None):
    Mx = sample_new(rng, k, bias); Ex = sample_new(rng, k)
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
    print('A=%s B=%s c=%s h=%s T=%s D=%s H=%s K=%s' % (A_, B_, c_, h_, T_, D_, H_, K_))
    if mode == 'area':
        old, oldf, res = area()
        tot = [float(old) + r for r in res]
        print('old polygons exact %s (formula %s) ; new-part integral at two resolutions %.9f, %.9f' % (old, oldf, res[0], res[1]))
        th = tot[1] + (tot[1] - tot[0])          # Richardson-style estimate for a first-order boundary error
        print('LIMITING AREA ~ %.9f (raw %.9f) ; claimed quadrature 0.29624503427 ; coefficient %.8f (claimed ~2.64963177)' %
              (th, tot[1], 2 * math.sqrt(math.log2(1 / th))))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        for b in (None, 'switch', 'K', 'edge'):
            print('mixed returns, middles %-7s:' % (b or 'uniform'), mixed(rng, k, b)); sys.stdout.flush()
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
