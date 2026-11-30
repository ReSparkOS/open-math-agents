"""Independent check of ChatGPT's flat-wall, guard-free corner tile (board 0184, Constant-wall-guard-free-corner.md),
written from the stated definitions. d=1/3, L=A=7/12, c=29/24, B=13/12, delta=3/67, trim e, wall xi=2e, pole C=L-e.
Old: lower x>1/2, 7/12<s<13/12, x-1/2+(s-7/12)>delta; right x>1/2, s>13/12+e, y<1/2-xi; left x<1/2, y>1/2, s>13/12+e,
x+s>3/2+e-xi; all s<29/24. New bases (a, n), b = L-a-n: 0<a<1/2, e<n<U(a), roof U = 1/4 | 1/4+a-a0 | 3/8 | 7/12-a on
(0,a0) | (a0,a0+1/8) | (a0+1/8,5/24) | (5/24,1/2), a0 = 1/12+xi-delta; both odd lifts; zero lift iff
(1+e) U(a/2) (C-a) < n (C-a/2).  modes: area | rows seed k | peel q.. | sumset"""
import sys, math, time, itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner')
import corner_check as cc
L_ = F(7, 12); c_ = F(29, 24); A_ = F(7, 12); B_ = F(13, 12); dl_ = F(3, 67); h_ = F(1, 4); H_ = F(3, 8)
assert 3 - 2 * c_ == L_ and A_ == F(3, 4) - F(1, 6) and B_ == A_ + F(1, 2)
E = 1e-7; XI = 2 * E
Lf, cf, Af, Bf, dlf, hf, Hf = map(float, (L_, c_, A_, B_, dl_, h_, H_))
a0f = 1 / 12 + XI - dlf; Cf = Lf - E
def U(a):
    a = np.asarray(a, float)
    return np.select([a < a0f, a < a0f + .125, a < 5 / 24], [np.full(a.shape, .25), .25 + a - a0f, np.full(a.shape, .375)], 7 / 12 - a)
def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf) & ((X1 - .5) + (s - Af) > dlf)) |
                      ((X1 > .5) & (s > Bf + E) & (X2 < .5 - XI)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + E) & (X1 + s > 1.5 + E - XI)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = Lf - a - b
    S = (a > 0) & (a < .5) & (n > E) & (n < U(a)) & (b > 0)
    odd = S & (t1 != t2)
    zero = S & (t1 == 0) & (t2 == 0) & ((1 + E) * U(a / 2) * (Cf - a) < n * (Cf - a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (Cf - a), np.nan), s

def area():
    half = F(1, 2)
    oldA = (F(1, 4) - (A_ - half) ** 2) / 2 + (c_ - 1) / 2 - dl_ ** 2 / 2          # limit e -> 0
    a0 = F(1, 12) - dl_
    I = a0 * F(1, 4) + (F(1, 4) * F(1, 8) + F(1, 8) ** 2 / 2) + F(3, 8) * (F(5, 24) - a0 - F(1, 8)) \
        + (L_ * (half - F(5, 24)) - (half ** 2 - F(5, 24) ** 2) / 2)
    # zero sheet base area: integral over a of [U(a) - U(a/2)(L-a)/(L-a/2)]_+ (limit e -> 0), 1-D, breakpoints
    def Ue(x):
        x = np.asarray(x, float); a0e = float(a0)
        return np.select([x < a0e, x < a0e + .125, x < 5 / 24], [np.full(x.shape, .25), .25 + x - a0e, np.full(x.shape, .375)], 7 / 12 - x)
    bps = sorted(set([0.0, 0.5, float(a0), float(a0) + .125, 5 / 24, 2 * float(a0), 2 * float(a0) + .25, 5 / 12]))
    bps = [x for x in bps if 0 <= x <= .5]
    Z = 0.0
    for lo, hi in zip(bps, bps[1:]):
        m = 200001; x = lo + (np.arange(m) + .5) * ((hi - lo) / m)
        g = np.clip(Ue(x) - Ue(x / 2) * (Lf - x) / (Lf - x / 2), 0, None); Z += float(g.sum() * (hi - lo) / m)
    tot = float(oldA) + (2 * float(I) + Z) / 4
    return oldA, I, Z, tot

def sample_new(rng, k, bias=None):
    out = []; got = 0
    while got < k:
        m = 4 * k
        aa = rng.uniform(0, .5, m); nn = rng.uniform(0, Hf, m)
        if bias == 'shoulder': aa = rng.uniform(a0f - .01, 5 / 24, m); nn = rng.uniform(.23, Hf, m)
        if bias == 'edge': aa = rng.uniform(.4, .5, m); nn = rng.uniform(0, .2, m)
        if bias == 'low': nn = rng.uniform(0, .07, m)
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
    low = [(1, 0, half), (1, 1, A_), (-1, -1, -B_)] + ([(2, 1, dl_ + half + A_)] if cut else [])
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
    n0 = 2 * c_ - 1; a0 = F(1, 12) - dl_                       # limit wall xi -> 0
    common = [(0, -1, -1), (1, 1, n0)]                         # b > 0 (w2 < 1), n > 0
    reg = {'flat': common + [(1, 0, 1 - a0), (-1, 0, -1), (-1, -1, -(n0 + h_))],
           'shoulder': common + [(1, 0, 1 - a0 - F(1, 8)), (-1, 0, -(1 - a0)), (-2, -1, -(n0 + h_ + 1 - a0))],
           'top': common + [(1, 0, F(19, 24)), (-1, 0, -(1 - a0 - F(1, 8))), (-1, -1, -(n0 + H_))],
           'edge': common + [(1, 0, half), (-1, 0, -F(19, 24))]}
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
    return len(pieces), len(sums), bad, tot

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        oldA, I, Z, tot = area()
        print('old area (limit) %s = %.12f ; odd base area I = %s = %.12f ; zero base area %.12f' % (oldA, float(oldA), I, float(I), Z))
        print('LIMITING AREA %.12f coefficient %.9f ; claimed positive-trim area in [0.297131806338, 0.297131806386]' % (tot, 2 * math.sqrt(math.log2(1 / tot))))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        for b, eb in ((None, None), ('low', None), ('edge', None), ('shoulder', None), (None, 'shoulder'), ('shoulder', 'shoulder'), ('low', 'shoulder')):
            print('mixed returns, middles %-9s endpoints %-9s:' % (b or 'uniform', eb or 'uniform'), mixed(rng, k, b, eb)); sys.stdout.flush()
        print('new middle between two old points: %d' % two_old(rng, k))
        print('new-new-new: %d violations, %d base-midpoint rows' % three_new(rng, k))
        for eps in (1e-2, 1e-3):
            rows, worst = old_rows(rng, k, eps)
            print('old rows at eps=%g: %d rows, minimum slack %.4g%s' % (eps, rows, worst, '' if worst >= 0 else '  VIOLATION'))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'sumset':
        for cut in (True, False):
            npc, ns, bad, tot = sumset(cut)
            print('%s: %d old pieces, %d Minkowski sums, overlapping cases %d, total overlap area %.3e' % ('with cut' if cut else 'NO cut (control)', npc, ns, len(bad), float(tot)))
            for b_ in sorted(bad, key=lambda t: -t[3])[:4]: print('   ', b_)
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); Kc, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(Kc.sum()), 'PEELS' if not Kc.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
