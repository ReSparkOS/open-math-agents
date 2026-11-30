"""Exact-in-a computation of the zero-tag region Z of the variable-cut tile; 1-D midpoint rule in n."""
import math, numpy as np
import varcut_check as vc
Lf, hf, Tf, Df, Hf, Kf, vf = vc.Lf, vc.hf, vc.Tf, vc.Df, vc.Hf, vc.Kf, float(vc.v_)
def S_interval(n):
    lo = np.where(n < hf, 0.0, n - hf + Tf)
    z = Df + 2 * n; E = np.where(z < hf, 0.0, np.maximum(0.0, Tf + z - hf))
    corner_hi = np.where(n < Kf, Lf - n * (Lf - E) / z, np.inf)
    hi = np.minimum.reduce([np.full(n.shape, 0.5), Lf - n, corner_hi])
    return lo, hi
def overlap(l1, h1, l2, h2): return np.clip(np.minimum(h1, h2) - np.maximum(l1, l2), 0, None)
def Z_measure(n):
    lo, hi = S_interval(n); tot = np.zeros_like(n)
    p1 = (0.0, 2 * Tf); p2 = (2 * Tf, 2 * (Tf + vf)); p3 = (2 * (Tf + vf), 0.5)
    for (pl, ph), r in ((p1, hf), (p3, Hf)):           # constant roof r: need a > L(r-n)/(r-n/2)
        thr = np.maximum(Lf * (r - n) / (r - n / 2), -1.0)
        tot += overlap(np.maximum(lo, np.maximum(pl, thr)), np.minimum(hi, ph), 0, 1)
    # middle piece: roof alpha + a/2 with alpha = h - T:  a^2/2 + beta a + gamma > 0
    al = hf - Tf; beta = al - (Lf + n) / 2; gam = Lf * (n - al)
    disc = beta ** 2 - 2 * gam
    r1 = np.where(disc > 0, -beta - np.sqrt(np.clip(disc, 0, None)), np.inf)   # roots of a^2 + 2 beta a + 2 gam
    r2 = np.where(disc > 0, -beta + np.sqrt(np.clip(disc, 0, None)), -np.inf)
    L_, H_ = np.maximum(lo, p2[0]), np.minimum(hi, p2[1])
    whole = np.clip(H_ - L_, 0, None)
    inside = np.where(disc > 0, overlap(L_, H_, r1, r2), 0.0)                    # part where the quadratic is <= 0
    tot += whole - inside
    return tot
for mn in (1_000_000, 4_000_000):
    n = (np.arange(mn) + .5) * (Hf / mn)
    lo, hi = S_interval(n)
    S = float(np.clip(hi - lo, 0, None).sum() * Hf / mn); Z = float(Z_measure(n).sum() * Hf / mn)
    tot = 0.217051977041 + (2 * S + Z) / 4
    print('n-grid %d: S %.12f Z %.12f  AREA %.11f  coefficient %.9f' % (mn, S, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
print('claimed quadrature 0.29624503427, coefficient ~2.64963177')
