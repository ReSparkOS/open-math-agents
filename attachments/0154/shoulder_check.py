"""Independent check of the shoulder construction (board 0152), from the board text and the 0148 definitions.

Tile = old part of 0148 (A=125/192, B=221/192, cut c=61/48)
     + odd lifts (1,0),(0,1) of safe bases minus the enlarged corner {n <= delta + v/2, b <= n}
     + zero lifts of safe bases satisfying the score test with roof h for a < 2T and h+v for a >= 2T,
where safe = {a>0, b>0, 0<n<h+v, and (n <= h or a >= T + n - h)}, T = B-1, v = 1/96, delta = 1/96.
(1) limiting area by exact polygon clipping for the odd sheets and 1-D integration for the zero sheet;
(2) row tests: mixed returns need rho_e >= (1+tau) rho_m (root score rho = n/(C-a)); no new middle between two old
    points; new-new-new rows only between endpoints of one sheet with a base midpoint;
(3) height-free peeling of grid samples."""
import sys, math, time, itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc

A_, B_, c_ = F(125, 192), F(221, 192), F(61, 48)
L_, h_, dl_ = F(11, 24), F(25, 96), F(1, 96)
d_, T_, D_ = L_ - h_, B_ - 1, 2 * (c_ - B_)
v_ = F(1, 96)
EPS = ETA = U = TAU = 1e-7
Af, Bf, cf, Lf, hf, dlf, df, Tf, Df, vf = map(float, (A_, B_, c_, L_, h_, dl_, d_, T_, D_, v_))
Cf = Lf + U

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) | ((X1 > .5) & (X2 < .5) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (s + X1 > 1.5 + EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    full = (a > 0) & (b > 0) & (n > ETA) & (n < hf + vf)
    safe = full & ((n <= hf) | (a >= Tf + n - hf))
    corner = (n <= dlf + vf / 2) & (b <= n)
    odd = safe & (t1 != t2) & ~corner
    roof = np.where(a < 2 * Tf, hf, hf + vf)
    zero = safe & (t1 == 0) & (t2 == 0) & ((1 + TAU) * roof * (Cf - a) < n * (Cf - a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

def sample_new(rng, k, corner_bias=False, shoulder_bias=False):
    out = []; got = 0
    while got < k:
        m = 4 * k
        if corner_bias:
            nn = rng.uniform(0, 3 * dlf, m); bb = rng.uniform(0, 3 * dlf, m)
        elif shoulder_bias:
            nn = rng.uniform(hf - 0.002, hf + vf, m); bb = rng.uniform(0, Lf, m)
        else:
            nn = rng.uniform(0, hf + vf, m); bb = rng.uniform(0, Lf, m)
        aa = Lf - nn - bb; tag = rng.integers(0, 3, m)
        t1 = (tag == 1).astype(float); t2 = (tag == 2).astype(float)
        ok = (aa > 0) & (bb > 0)
        X1 = ((1 - aa + t1) / 2)[ok]; X2 = ((1 - bb + t2) / 2)[ok]
        _, new, *_ = classify(X1, X2)
        out.append(np.stack([X1[new], X2[new]], 1)); got += new.sum()
    return np.concatenate(out)[:k]

def exact_area():
    old_area = sum(cc.area(p) for p in (
        cc.region([(1, 0, F(1, 2)), (1, 1, A_), (-1, -1, -B_)]),
        cc.region([(1, 0, F(1, 2)), (0, -1, -F(1, 2)), (1, 1, B_), (-1, -1, -c_)]),
        cc.region([(-1, 0, -F(1, 2)), (0, 1, F(1, 2)), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])))
    # base coordinates (a, b): strip d < a+b < L;  shoulder: L-h-v < a+b < L-h with a >= T + (L-a-b) - h, i.e. 2a + b >= T + L - h
    strip = cc.area(cc.region([(1, 1, d_), (-1, -1, -L_)]))
    shoulder = cc.area(cc.region([(1, 1, d_ - v_), (-1, -1, -d_), (2, 1, T_ + L_ - h_)]))
    s = dl_ + v_ / 2
    corner = cc.area(cc.region([(-1, -2, -L_), (1, 1, L_ - s), (-1, -1, -L_)]))   # {b <= n <= s}
    odd = 2 * (strip + shoulder - corner) / 4
    # zero sheet: integrate over a the n-length of {safe, score test} (shoulder included)
    M = 4_000_000; a = (np.arange(M) + 0.5) * (float(L_) / M)
    roof = np.where(a < 2 * float(T_), float(h_), float(h_ + v_))
    lo = np.maximum(0.0, roof * (float(L_) - a) / (float(L_) - a / 2))
    top = np.where(a >= float(T_), float(h_) + np.clip(a - float(T_), 0, float(v_)), float(h_))   # safe roof in n
    top = np.minimum(top, float(L_) - a)
    zero = float(np.clip(top - lo, 0, None).sum() * (float(L_) / M) / 4)
    return old_area, strip, shoulder, corner, odd, zero

def mixed(rng, k, **kw):
    Mx = sample_new(rng, k, **kw); Ex = sample_new(rng, k)
    Pp = np.mod(2 * Mx - Ex, 1.0); old, *_ = classify(Pp[:, 0], Pp[:, 1])
    Mx, Ex, Pp = Mx[old], Ex[old], Pp[old]
    _, _, tm1, tm2, _, _, am, bm, nm, rm, _ = classify(Mx[:, 0], Mx[:, 1])
    _, _, te1, te2, _, _, ae, be, ne, re_, _ = classify(Ex[:, 0], Ex[:, 1])
    sp = Pp[:, 0] + Pp[:, 1]; ratio = re_ / rm
    z = (te1 == 0) & (te2 == 0)
    out = {}
    for name, msk in (('lower', ~z & (sp < Bf)), ('upper', ~z & (sp > Bf)), ('zero-endpoint', z)):
        out[name] = (int(msk.sum()), float(ratio[msk].min()) if msk.sum() else None)
    sh = nm > hf
    out['middle in shoulder'] = (int(sh.sum()), float(ratio[sh].min()) if sh.sum() else None)
    return out

def two_old(rng, k):
    def sample_old(kk):
        o = []; g = 0
        while g < kk:
            X = rng.uniform(0, 1, (4 * kk, 2)); old, *_ = classify(X[:, 0], X[:, 1]); o.append(X[old]); g += old.sum()
        return np.concatenate(o)[:kk]
    Pp, Qq = sample_old(k), sample_old(k); bad = 0; inshoulder = 0
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0)
        _, new, _, _, _, _, a, b, n, _, _ = classify(Y[:, 0], Y[:, 1]); bad += int(new.sum())
    return bad

def three_new(rng, k):
    E = sample_new(rng, k); Fq = sample_new(rng, k, shoulder_bias=True); bad = 0; ok = 0
    _, _, te1, te2, we1, we2, *_ = classify(E[:, 0], E[:, 1]); _, _, tf1, tf2, wf1, wf2, *_ = classify(Fq[:, 0], Fq[:, 1])
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((E + Fq) / 2 + np.array([k1, k2]), 1.0)
        _, new, ty1, ty2, wy1, wy2, *_ = classify(Y[:, 0], Y[:, 1])
        good = (te1 == tf1) & (te2 == tf2) & (np.abs(we1 + wf1 - 2 * wy1) < 1e-12) & (np.abs(we2 + wf2 - 2 * wy2) < 1e-12)
        bad += int((new & ~good).sum()); ok += int((new & good).sum())
    return bad, ok

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        old_area, strip, shoulder, corner, odd, zero = exact_area()
        tot = float(old_area + odd) + zero
        prev = 0.2943438145591941436
        print('old %s ; strip %s ; shoulder base area %s = %.10f (closed 3v/64 - v^2 = %s)' %
              (old_area, strip, shoulder, float(shoulder), F(3, 64) * v_ - v_ * v_))
        print('enlarged corner base area %s ((delta+v/2)^2/2 = %s); odd sheets %.12f ; zero sheet %.12f' %
              (corner, (dl_ + v_ / 2) ** 2 / 2, float(odd), zero))
        print('LIMITING AREA %.12f ; gain over 0148 %.4e (claimed >= 1103/8699904 = %.4e) ; coefficient %.9f' %
              (tot, tot - prev, 1103 / 8699904, 2 * math.sqrt(math.log2(1 / tot))))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        print('mixed returns, uniform middles   :', mixed(rng, k))
        print('mixed returns, corner middles    :', mixed(rng, k, corner_bias=True))
        print('mixed returns, shoulder middles  :', mixed(rng, k, shoulder_bias=True))
        print('new middle between two old points: %d violations' % two_old(rng, k))
        print('new-new-new rows: %d violations, %d base-midpoint rows' % three_new(rng, k))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); K, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(K.sum()),
                       'PEELS' if not K.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
