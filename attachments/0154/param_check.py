"""Row tests of shoulder_check.py at other parameters: python3 param_check.py delta v sharp(0/1)"""
import sys, numpy as np
import shoulder_check as sc
dl, v, sharp = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
sc.cf = 245/192 - dl/2; sc.hf = 0.25 + dl; sc.Lf = 3 - 2*sc.cf; sc.Df = 0.25 - dl; sc.dlf = dl; sc.vf = v
sc.df = sc.Lf - sc.hf; sc.Cf = sc.Lf + sc.U
orig = sc.classify
def classify(X1, X2):
    s = X1 + X2; f = sc
    old = (s < f.cf) & (((X1 > .5) & (s > f.Af) & (s < f.Bf)) | ((X1 > .5) & (X2 < .5) & (s > f.Bf + f.EPS)) |
                        ((X1 < .5) & (X2 > .5) & (s > f.Bf + f.EPS) & (s + X1 > 1.5 + f.EPS)))
    t1 = (2*X1 >= 1).astype(np.int8); t2 = (2*X2 >= 1).astype(np.int8)
    w1 = 2*X1 - t1; w2 = 2*X2 - t2; a = 1 - w1; b = 1 - w2; n = f.Lf - a - b
    full = (a > 0) & (b > 0) & (n > f.ETA) & (n < f.hf + f.vf)
    safe = full & ((n <= f.hf) | (a >= f.Tf + n - f.hf))
    s_ = f.dlf + f.vf/2
    corner = (n <= s_) & ((b <= n*f.Cf/(f.Df + 2*n) - n - f.U - 1e-6) if sharp else (b <= n))
    odd = safe & (t1 != t2) & ~corner
    roof = np.where(a < 2*f.Tf, f.hf, f.hf + f.vf)
    zero = safe & (t1 == 0) & (t2 == 0) & ((1 + f.TAU)*roof*(f.Cf - a) < n*(f.Cf - a/2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n/(f.Cf - a), np.nan), s
sc.classify = classify
rng = np.random.default_rng(17); k = 3_000_000
print('delta %.5f v %.5f %s corner: c=%.6f h=%.6f L=%.6f D=%.6f d=%.6f' % (dl, v, 'sharp' if sharp else 'board', sc.cf, sc.hf, sc.Lf, sc.Df, sc.df))
for kw in ({}, {'corner_bias': True}, {'shoulder_bias': True}):
    print('  mixed', kw or 'uniform', sc.mixed(rng, k, **kw))
print('  two old endpoints with a new middle: %d' % sc.two_old(rng, k))
print('  new-new-new violations %d (of %d base-midpoint rows)' % sc.three_new(rng, k))
