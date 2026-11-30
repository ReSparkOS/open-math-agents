"""Independent check of the 'thirds' point of board 0156, from its text only.
Parameters: d = h = 3/10, L = 3/5, c = 6/5, A = 3/5, B = 11/10, T = 1/10, D = 1/5.
Old part: EHPS polygon cases with these A, B, cut at level c (slant 2x1+x2 > 3/2 kept).
Odd sheets (tags 10, 01): bases with 0<a<1/2, b>0, 0<n<2/5 and (n<h or n<h+a-T), n = L-a-b.
Zero sheet (tag 00): the same bases with n(C-a/2) > (1+t) max(h, 1/5+a/2) (C-a), C = L+u.
Checks: exact area (polygon clipping + 1-D integral), the claimed closed form, row tests with root scores,
old rows with the explicit EHPS height f = (24/eps^2) lev^2 + 6 g(x1), and height-free peeling."""
import sys, math, itertools, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc

A_, B_, c_ = F(3, 5), F(11, 10), F(6, 5)
L_, h_, T_, D_, NCAP = F(3, 5), F(3, 10), F(1, 10), F(1, 5), F(2, 5)
EPS = ETA = U = TAU = 1e-7
Af, Bf, cf, Lf, hf, Tf, Df, NCf = map(float, (A_, B_, c_, L_, h_, T_, D_, NCAP))
Cf = Lf + U

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) | ((X1 > .5) & (X2 < .5) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (s + X1 > 1.5 + EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    base = (a > 0) & (a < .5) & (b > 0) & (n > ETA) & (n < NCf) & ((n < hf) | (n < hf + a - Tf))
    odd = base & (t1 != t2)
    zero = base & (t1 == 0) & (t2 == 0) & (n * (Cf - a / 2) > (1 + TAU) * np.maximum(hf, 0.2 + a / 2) * (Cf - a))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

def exact_area(M=4_000_000):
    half = F(1, 2)
    old = sum(cc.area(p) for p in (
        cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_)]),
        cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
        cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])))
    # base region in (a, b): 0<a<1/2, b>0, a+b<L (n>0), a+b > L-2/5 (n<2/5), and (a+b > L-h  or  2a+b > L-h+T)
    basecut = [(-1, 0, -half), (-1, -1, -L_), (1, 1, L_ - NCAP)]
    R1 = cc.area(cc.region(basecut + [(1, 1, L_ - h_)]))
    R2 = cc.area(cc.region(basecut + [(2, 1, L_ - h_ + T_)]))
    R12 = cc.area(cc.region(basecut + [(1, 1, L_ - h_), (2, 1, L_ - h_ + T_)]))
    R = R1 + R2 - R12
    odd = 2 * R / 4
    a = (np.arange(M) + .5) * (0.5 / M)
    top = np.minimum.reduce([np.full(M, float(NCAP)), float(L_) - a, np.maximum(float(h_), float(h_) + a - float(T_))])
    lo = np.maximum(float(h_), 0.2 + a / 2) * (float(L_) - a) / (float(L_) - a / 2)
    zero = float(np.clip(top - lo, 0, None).sum() * (0.5 / M) / 4)
    return old, R, odd, zero

def sample_new(rng, k, bias=None):
    out = []; got = 0
    while got < k:
        m = 4 * k
        nn = rng.uniform(0, NCf, m); aa = rng.uniform(0, .5, m)
        if bias == 'low': nn = rng.uniform(0, 0.12, m)
        if bias == 'tight': nn = rng.uniform(0.07, 0.13, m); aa = rng.uniform(0.25, .5, m)
        bb = Lf - aa - nn; tag = rng.integers(0, 3, m)
        t1 = (tag == 1).astype(float); t2 = (tag == 2).astype(float)
        ok = bb > 0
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
    Pp = np.mod(2 * Mx - Ex, 1.0); old, *_ = classify(Pp[:, 0], Pp[:, 1])
    Mx, Ex, Pp = Mx[old], Ex[old], Pp[old]
    _, _, tm1, tm2, _, _, am, bm, nm, rm, _ = classify(Mx[:, 0], Mx[:, 1])
    _, _, te1, te2, _, _, ae, be, ne, re_, _ = classify(Ex[:, 0], Ex[:, 1])
    sp = Pp[:, 0] + Pp[:, 1]; ratio = re_ / rm; z = (te1 == 0) & (te2 == 0)
    out = {}
    for name, msk in (('lower', ~z & (sp < Bf)), ('upper', ~z & (sp > Bf)), ('zero-endpoint', z)):
        if msk.sum():
            i = np.argmin(ratio[msk]); out[name] = (int(msk.sum()), round(float(ratio[msk][i]), 6), 'at n_m=%.4f a_m=%.4f n_e=%.4f a_e=%.4f' % (nm[msk][i], am[msk][i], ne[msk][i], ae[msk][i]))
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
    """old rows with the explicit EHPS height: f(x)+f(z)-2f(y) >= |x-z|^2 (representative distance)"""
    W = 24 / eps ** 2
    def f(X):
        g = np.where(X[:, 0] < .5, X[:, 0] ** 2, (X[:, 0] - .5) ** 2)
        return W * (X[:, 0] + X[:, 1]) ** 2 + 6 * g
    global EPS
    saved = EPS; EPS = eps
    Pp, Qq = sample_old(rng, k), sample_old(rng, k); worst = np.inf; rows = 0; where = None
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0); old, *_ = classify(Y[:, 0], Y[:, 1])
        dist = ((Pp - Qq) ** 2).sum(1); m = old & (dist > 0)
        if m.sum() == 0: continue
        gain = f(Pp[m]) + f(Qq[m]) - 2 * f(Y[m]) - dist[m]; rows += int(m.sum())
        i = np.argmin(gain)
        if gain[i] < worst: worst = gain[i]; where = (Pp[m][i], Qq[m][i], Y[m][i])
    EPS = saved
    return rows, worst, where

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        old, R, odd, zero = exact_area()
        tot = float(old + odd) + zero
        claim = 181 / 800 + 0.09 * math.log(6 / 5) + 0.24 * math.log(5 / 4)
        print('old polygons %s = %.12f ; odd base region %s ; odd sheets %.12f ; zero sheet %.12f' % (old, float(old), R, float(odd), zero))
        print('LIMITING AREA %.12f ; claimed 181/800 + (9/100)log(6/5) + (6/25)log(5/4) = %.12f ; diff %.2e' % (tot, claim, tot - claim))
        print('coefficient %.7f (claimed finite target 2.649759 from 0.29621068206835777)' % (2 * math.sqrt(math.log2(1 / tot))))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        for b in (None, 'low', 'tight'):
            print('mixed returns, middles %-7s:' % (b or 'uniform'), mixed(rng, k, b))
        print('new middle between two old points: %d' % two_old(rng, k))
        print('new-new-new: %d violations, %d base-midpoint rows' % three_new(rng, k))
        for eps in (1e-2, 1e-3):
            rows, worst, where = old_rows(rng, k, eps)
            print('old rows at eps=%g: %d rows, minimum f(x)+f(z)-2f(y)-|x-z|^2 = %.4g %s' % (eps, rows, worst, '' if worst >= 0 else 'VIOLATION at %s' % (where,)))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); K, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(K.sum()), 'PEELS' if not K.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
