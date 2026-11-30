"""Independent check of the corner-deletion candidate (board 0148), written from the board text and the paper's
Section 3 definitions; no code is shared with phase21_mixed_corner_referee.py.

Candidate: A = 125/192, B = 221/192 kept; c = 245/192 - delta/2, h = 1/4 + delta, L = 3 - 2c, delta = 1/96.
Both one-bit sheets lose the base corner {n <= delta, b <= n}; zero patch Z as in the paper with the new h, L.
  (1) exact limiting area: polygons by exact rational clipping, the strip and corner exactly, the zero sheet both by
      its closed form (derived here) and by direct numerical integration of its defining inequality;
  (2) row tests on random and targeted samples: every mixed return (old endpoint, new middle, new endpoint) must have
      root score ratio rho_e/rho_m >= 1 + tau; no new middle between two old points; new-new-new rows only inside
      one sheet with an ordinary base row; the claimed lower-return inequality n_e > (1/4 - delta) + 2 n_m;
  (3) height-free peeling of rational grid samples (a non-empty core rules out every height)."""
import sys, time, itertools, math
from fractions import Fraction as F
from decimal import Decimal, getcontext
import numpy as np

DELTA = F(1, 96)
A_, B_ = F(125, 192), F(221, 192)
C0 = F(245, 192)
c_ = C0 - DELTA / 2
h_ = F(1, 4) + DELTA
L_ = 3 - 2 * c_
d_ = L_ - h_
D_ = F(1, 4) - DELTA

# ---------- (1) exact area ----------
def clip(poly, a, b, k):
    """keep the part of a convex polygon with a*x + b*y > k (closure), exact Fractions (Sutherland-Hodgman)"""
    out = []
    n = len(poly)
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        fp, fq = a * P[0] + b * P[1] - k, a * Q[0] + b * Q[1] - k
        if fp >= 0: out.append(P)
        if (fp >= 0) != (fq >= 0):
            tt = fp / (fp - fq)
            out.append((P[0] + tt * (Q[0] - P[0]), P[1] + tt * (Q[1] - P[1])))
    return out

def area(poly):
    s = 0
    for i in range(len(poly)):
        (x1, y1), (x2, y2) = poly[i], poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2

def region(halfplanes):
    poly = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    for hp in halfplanes:
        poly = clip(poly, *hp)
        if not poly: return []
    return poly

def exact_area():
    half = F(1, 2)
    Plow = region([(1, 0, half), (1, 1, A_), (-1, -1, -B_)])
    Pright = region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)])
    Pleft = region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])
    old = area(Plow) + area(Pright) + area(Pleft)
    # strip in base coordinates (a, b) on the unit square: a > 0, b > 0, d < a + b < L
    strip = area(region([(1, 1, d_), (-1, -1, -L_)]))
    # corner {0 < b <= n <= delta}, n = L - a - b:  b <= L - a - b  <=>  a + 2b <= L ;  L - a - b <= delta
    corner = area(region([(-1, -2, -L_), (1, 1, L_ - DELTA), (-1, -1, -L_)]))
    odd = 2 * (strip - corner) / 4
    return old, strip, corner, odd, (area(Plow), area(Pright), area(Pleft))

def zero_closed(prec=40):
    getcontext().prec = prec
    L, d = Decimal(L_.numerator) / Decimal(L_.denominator), Decimal(d_.numerator) / Decimal(d_.denominator)
    h = L - d
    base = -2 * L * d + Decimal(3) / 2 * d * d + 2 * L * h * (L / h).ln()     # doubled (a,n) area, derived above
    return base / 4

def zero_numeric(steps=4_000_000):
    L, h, d = float(L_), float(h_), float(d_)
    a = (np.arange(steps) + 0.5) * (2 * d / steps)
    lo = h * (L - a) / (L - a / 2); hi = np.minimum(h, L - a)
    return float(np.clip(hi - lo, 0, None).sum() * (2 * d / steps) / 4)

# ---------- membership (floats, small trims) ----------
EPS = ETA = U = TAU = 1e-7
Lf, hf, cf, Af, Bf, df, Df, dl = float(L_), float(h_), float(c_), float(A_), float(B_), float(d_), float(D_), float(DELTA)
Cf = Lf + U

def classify(X1, X2):
    s = X1 + X2
    old = (s < cf) & (((X1 > .5) & (s > Af) & (s < Bf)) | ((X1 > .5) & (X2 < .5) & (s > Bf + EPS)) |
                      ((X1 < .5) & (X2 > .5) & (s > Bf + EPS) & (s + X1 > 1.5 + EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2
    a = 1 - w1; b = 1 - w2; n = Lf - a - b
    strip = (a > 0) & (b > 0) & (n > ETA) & (n < hf)
    odd = strip & (t1 != t2) & ((n > dl) | (b > n))
    zero = strip & (t1 == 0) & (t2 == 0) & ((1 + TAU) * hf * (Cf - a) < n * (Cf - a / 2))
    new = odd | zero
    rho = np.where(new, n / (Cf - a), np.nan)
    return old, new, t1, t2, w1, w2, a, b, n, rho, s

def sample_new(rng, k, corner_bias=False):
    """random points of the new part: base (a, b) in the strip (or near the corner), random allowed tag"""
    out = []
    got = 0
    while got < k:
        m = 4 * k
        if corner_bias:
            nn = rng.uniform(0, 3 * dl, m); bb = rng.uniform(0, 3 * dl, m)
        else:
            nn = rng.uniform(0, hf, m); bb = rng.uniform(0, Lf, m)
        aa = Lf - nn - bb
        tag = rng.integers(0, 3, m)            # 0: (0,0), 1: (1,0), 2: (0,1)
        t1 = (tag == 1).astype(float); t2 = (tag == 2).astype(float)
        X1 = (1 - aa + t1) / 2; X2 = (1 - bb + t2) / 2
        ok = (aa > 0) & (bb > 0)
        X1, X2 = X1[ok], X2[ok]
        _, new, *_ = classify(X1, X2)
        out.append(np.stack([X1[new], X2[new]], 1)); got += new.sum()
    return np.concatenate(out)[:k]

def sample_old(rng, k):
    out = []; got = 0
    while got < k:
        X = rng.uniform(0, 1, (4 * k, 2)); old, *_ = classify(X[:, 0], X[:, 1])
        out.append(X[old]); got += old.sum()
    return np.concatenate(out)[:k]

def mixed_returns(rng, k, corner_bias=False):
    """rows p + e = 2m (mod 1) with m, e new and p old; p is determined by (m, e)"""
    M = sample_new(rng, k, corner_bias); E = sample_new(rng, k, False)
    Pp = np.mod(2 * M - E, 1.0)
    old, *_ = classify(Pp[:, 0], Pp[:, 1])
    M, E, Pp = M[old], E[old], Pp[old]
    _, _, tm1, tm2, _, _, am, bm, nm, rm, _ = classify(M[:, 0], M[:, 1])
    _, _, te1, te2, _, _, ae, be, ne, re_, _ = classify(E[:, 0], E[:, 1])
    sp = Pp[:, 0] + Pp[:, 1]
    ratio = re_ / rm
    zero_end = (te1 == 0) & (te2 == 0)
    lower = (~zero_end) & (sp < Bf); upper = (~zero_end) & (sp > Bf)
    rep = {}
    for nm_, msk in (('lower', lower), ('upper', upper), ('zero-endpoint', zero_end)):
        if msk.sum():
            rep[nm_] = (int(msk.sum()), float(ratio[msk].min()))
        else:
            rep[nm_] = (0, None)
    lowgap = float((ne - Df - 2 * nm)[lower].min()) if lower.sum() else None
    lower_small_nm = float(nm[lower].max()) if lower.sum() else None
    lower_b_minus_n = float((bm - nm)[lower].min()) if lower.sum() else None
    zero_mid_lower = int((lower & (tm1 == 0) & (tm2 == 0)).sum())
    return rep, lowgap, lower_small_nm, lower_b_minus_n, zero_mid_lower

def two_old_endpoints(rng, k):
    Pp = sample_old(rng, k); Qq = sample_old(rng, k); bad = 0
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((Pp + Qq) / 2 + np.array([k1, k2]), 1.0)
        _, new, *_ = classify(Y[:, 0], Y[:, 1]); bad += int(new.sum())
    return bad

def three_new(rng, k):
    E = sample_new(rng, k); Fq = sample_new(rng, k); bad = 0; same = 0; cross_mid_tag = 0
    _, _, te1, te2, we1, we2, *_ = classify(E[:, 0], E[:, 1])
    _, _, tf1, tf2, wf1, wf2, *_ = classify(Fq[:, 0], Fq[:, 1])
    for k1, k2 in itertools.product((0, .5), repeat=2):
        Y = np.mod((E + Fq) / 2 + np.array([k1, k2]), 1.0)
        _, new, ty1, ty2, wy1, wy2, *_ = classify(Y[:, 0], Y[:, 1])
        # endpoints on one sheet with base midpoint w_y; the middle may carry any tag (heights depend on the base only)
        ordinary = (te1 == tf1) & (te2 == tf2) & \
                   (np.abs(we1 + wf1 - 2 * wy1) < 1e-12) & (np.abs(we2 + wf2 - 2 * wy2) < 1e-12)
        cross_mid_tag += int((new & ordinary & ((ty1 != te1) | (ty2 != te2))).sum())
        bad += int((new & ~ordinary).sum()); same += int((new & ordinary).sum())
    return bad, same, cross_mid_tag

# ---------- (3) peeling ----------
def member_grid(q, ph):
    i = np.arange(q)
    X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
    old, new, *_ = classify(X1, X2)
    return old | new

def peel(Sg):
    q = Sg.shape[0]; hq = q // 2; idx2 = (2 * np.arange(q)) % q; cous = list(itertools.product([0, hq], repeat=2))
    K = Sg.copy(); rounds = 0
    while K.any():
        Fk = np.fft.rfft2(K.astype(np.float64)); Cv = np.rint(np.fft.irfft2(Fk * Fk, s=K.shape)).astype(np.int64)
        nc = sum(np.roll(K, shift=c, axis=(0, 1)).astype(np.int64) for c in cous)
        r = np.where(K, Cv[np.ix_(idx2, idx2)] - nc, 0)
        notexp = K & (r != 0)
        bad = np.zeros_like(K)
        for c in cous: bad |= np.roll(notexp, shift=c, axis=(0, 1))
        rem = K & ~bad
        if not rem.any(): break
        K &= ~rem; rounds += 1
    return K, rounds

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        old, strip, corner, odd, pieces = exact_area()
        print('c=%s h=%s L=%s d=%s D=%s' % (c_, h_, L_, d_, D_))
        print('old polygons exact: low %s right %s left %s; total %s = %.16f' % (*pieces, old, float(old)))
        print('strip base area %s (closed (L^2-d^2)/2 = %s); corner base area %s (delta^2/2 = %s)' %
              (strip, (L_**2 - d_**2) / 2, corner, DELTA**2 / 2))
        print('old + two full odd sheets = %s ; 7/24 - 3/8192 = %s' % (old + 2 * strip / 4, F(7, 24) - F(3, 8192)))
        zc = zero_closed(); zn = zero_numeric()
        print('zero sheet physical area: closed form %s ; direct integration %.15f' % (zc, zn))
        getcontext().prec = 40
        tot = Decimal((old + odd).numerator) / Decimal((old + odd).denominator) + zc
        print('LIMITING AREA = %s' % tot)
        rec = Decimal(4823) / Decimal(18432) + Decimal(43) / Decimal(768) * (Decimal(43) / Decimal(24)).ln()
        print('record theta_1 = %s ; gain %s' % (rec, tot - rec))
        th = float(tot); print('coefficient 2*sqrt(log2(1/theta)) = %.12f (record %.12f)' %
                               (2 * math.sqrt(math.log2(1 / th)), 2 * math.sqrt(math.log2(1 / float(rec)))))
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
        k = int(float(sys.argv[3])) if len(sys.argv) > 3 else 2_000_000
        t0 = time.time()
        for bias in (False, True):
            rep, lowgap, nmax, bmn, zmid = mixed_returns(rng, k, corner_bias=bias)
            print('mixed returns (middle %s): %s' % ('near the corner' if bias else 'uniform', rep))
            print('   lower returns: min(n_e - D - 2 n_m) = %s ; max n_m = %s (delta = %.6f) ; min(b_m - n_m) = %s ; zero-tag middles %d'
                  % (lowgap, nmax, dl, bmn, zmid))
        print('new middle between two old points: %d violations' % two_old_endpoints(rng, k))
        bad, same, cmt = three_new(rng, k)
        print('new-new-new rows: %d violations (endpoints on different sheets or no base midpoint); %d base-midpoint rows, of which %d have a middle on another sheet' % (bad, same, cmt))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                t0 = time.time(); Sg = member_grid(q, ph); K, rounds = peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(K.sum()),
                       'PEELS' if not K.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
