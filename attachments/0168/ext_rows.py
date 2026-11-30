"""Lever 1, parts (ii)-(iii): the variable-cut tile with the cap a < 1/2 removed from the one-bit sheets (guard kept,
zero tag unchanged at a < 1/2), and the same row tests. Reports which row types fail, and where."""
import sys, itertools, numpy as np
sys.path.insert(0, '../varcut')
import varcut_check as vc
ACAP_ODD = float(sys.argv[1]) if len(sys.argv) > 1 else 10.0
orig_in_S = vc.in_S
def in_S_cap(a, b, n, cap, Lc=None):
    Lc = vc.Lf if Lc is None else Lc
    z = vc.Df + 2 * n; E = np.where(z < vc.hf, 0.0, np.maximum(0.0, vc.Tf + z - vc.hf))
    guard = (n >= vc.Kf) | (n * (Lc - E) < (Lc - a) * z)
    return (a > 0) & (a < cap) & (b > 0) & (n > vc.ETA) & (n < vc.Hf) & (n < np.maximum(vc.hf, vc.hf + a - vc.Tf)) & guard
def classify(X1, X2):
    s = X1 + X2
    old = (s < vc.cf) & (((X1 > .5) & (s > vc.Af) & (s < vc.Bf)) | ((X1 > .5) & (X2 < .5) & (s > vc.Bf + vc.EPS)) |
                         ((X1 < .5) & (X2 > .5) & (s > vc.Bf + vc.EPS) & (s + X1 > 1.5 + vc.EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = vc.Lf - a - b
    odd = in_S_cap(a, b, n, ACAP_ODD) & (t1 != t2)
    zero = in_S_cap(a, b, n, 0.5) & (t1 == 0) & (t2 == 0) & (n * (vc.Cf - a / 2) > (1 + vc.TAU) * (vc.Cf - a) * vc.R(a))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (vc.Cf - a), np.nan), s
vc.classify = classify
def sample_ext(rng, k):
    """new points in the extension region a > 1/2 (one-bit tags)"""
    out = []; got = 0
    while got < k:
        m = 4 * k; aa = rng.uniform(0.5, vc.Lf, m); nn = rng.uniform(0, 0.1125, m); bb = vc.Lf - aa - nn
        tag = rng.integers(1, 3, m); t1 = (tag == 1).astype(float); t2 = (tag == 2).astype(float); ok = bb > 0
        X1 = ((1 - aa + t1) / 2)[ok]; X2 = ((1 - bb + t2) / 2)[ok]
        _, new, *_ = classify(X1, X2); out.append(np.stack([X1[new], X2[new]], 1)); got += new.sum()
    return np.concatenate(out)[:k]
rng = np.random.default_rng(23); k = 1_500_000
E = sample_ext(rng, k)
print('extension points sampled:', len(E))
# (ii) hole: is the extension the middle of two old points?  sample old pairs, check middles that land in the extension
P = vc.sample_old(rng, 3 * k); Q = vc.sample_old(rng, 3 * k); hits = 0
for k1, k2 in itertools.product((0, .5), repeat=2):
    Y = np.mod((P + Q) / 2 + np.array([k1, k2]), 1.0); _, new, t1, t2, w1, w2, a, b, n, rho, s = classify(Y[:, 0], Y[:, 1])
    hits += int((new & (a > 0.5)).sum())
print('(ii) old pairs with a middle in the extension: %d of %d pairs x 4 middles' % (hits, len(P)))
# (iii) mixed returns with the middle in the extension, and with the endpoint in the extension
def mixed_with(Mx, Ex, label):
    Pp = np.mod(2 * Mx - Ex, 1.0); old, *_ = classify(Pp[:, 0], Pp[:, 1]); Mx, Ex, Pp = Mx[old], Ex[old], Pp[old]
    _, _, tm1, tm2, _, _, am, bm, nm, rm, _ = classify(Mx[:, 0], Mx[:, 1]); _, _, te1, te2, _, _, ae, be, ne, re_, _ = classify(Ex[:, 0], Ex[:, 1])
    sp = Pp[:, 0] + Pp[:, 1]; ratio = re_ / rm; z = (te1 == 0) & (te2 == 0)
    for name, msk in (('lower', ~z & (sp < vc.Bf)), ('upper', ~z & (sp > vc.Bf)), ('zero-endpoint', z)):
        if msk.sum():
            bad = msk & (ratio < 1); i = np.argmin(np.where(msk, ratio, np.inf))
            print('   %s %-13s rows %7d  min ratio %.4f  failures %d  (worst: n_m=%.4f a_m=%.4f n_e=%.4f a_e=%.4f)' %
                  (label, name, msk.sum(), ratio[i], bad.sum(), nm[i], am[i], ne[i], ae[i]))
print('(iii) mixed returns:')
mixed_with(E, vc.sample_new(rng, k), 'middle in extension  ')
mixed_with(vc.sample_new(rng, k), E, 'endpoint in extension')
# all-new rows involving the extension: carry rows (non-ordinary base midpoints)
F = vc.sample_new(rng, k); bad = 0; ok = 0; ex = None
_, _, te1, te2, we1, we2, *_ = classify(E[:, 0], E[:, 1]); _, _, tf1, tf2, wf1, wf2, *_ = classify(F[:, 0], F[:, 1])
for k1, k2 in itertools.product((0, .5), repeat=2):
    Y = np.mod((E + F) / 2 + np.array([k1, k2]), 1.0); _, new, ty1, ty2, wy1, wy2, ay, by, ny, ry, _ = classify(Y[:, 0], Y[:, 1])
    good = (te1 == tf1) & (te2 == tf2) & (np.abs(we1 + wf1 - 2 * wy1) < 1e-12) & (np.abs(we2 + wf2 - 2 * wy2) < 1e-12)
    m = new & ~good; bad += int(m.sum()); ok += int((new & good).sum())
    if m.any() and ex is None:
        i = np.argmax(m); ex = (E[i], F[i], Y[i], (te1[i], te2[i]), (tf1[i], tf2[i]), (ty1[i], ty2[i]))
print('(iii) all-new rows with an endpoint in the extension: %d non-ordinary (carry) rows, %d ordinary' % (bad, ok))
if ex is not None: print('   example carry row: e=%s f=%s middle=%s tags e%s f%s m%s' % ex)
