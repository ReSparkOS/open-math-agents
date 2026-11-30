"""Sharper corner for the 0148 family: on both odd sheets delete only bases with n < s and
b <= n*C/(D+2n) - n - u - margin  (C = L+u, D = 1/4 - s), i.e. exactly the middles whose root score can reach the
infimum (D+2n)/C of lower-return endpoint scores; then rerun the row tests of corner_check.py at step s."""
import sys, numpy as np
import corner_check as cc
s = float(sys.argv[1]); margin = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-6
c0 = 245 / 192; cc.cf = c0 - s / 2; cc.hf = 0.25 + s; cc.Lf = 3 - 2 * cc.cf; cc.df = cc.Lf - cc.hf; cc.Df = 0.25 - s
cc.dl = s; cc.Cf = cc.Lf + cc.U
def classify(X1, X2):
    S = X1 + X2
    old = (S < cc.cf) & (((X1 > .5) & (S > cc.Af) & (S < cc.Bf)) | ((X1 > .5) & (X2 < .5) & (S > cc.Bf + cc.EPS)) |
                         ((X1 < .5) & (X2 > .5) & (S > cc.Bf + cc.EPS) & (S + X1 > 1.5 + cc.EPS)))
    t1 = (2 * X1 >= 1).astype(np.int8); t2 = (2 * X2 >= 1).astype(np.int8)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2; a = 1 - w1; b = 1 - w2; n = cc.Lf - a - b
    strip = (a > 0) & (b > 0) & (n > cc.ETA) & (n < cc.hf)
    deleted = (n < s) & (b <= n * cc.Cf / (cc.Df + 2 * n) - n - cc.U - margin)
    odd = strip & (t1 != t2) & ~deleted
    zero = strip & (t1 == 0) & (t2 == 0) & ((1 + cc.TAU) * cc.hf * (cc.Cf - a) < n * (cc.Cf - a / 2))
    new = odd | zero
    return old, new, t1, t2, w1, w2, a, b, n, np.where(new, n / (cc.Cf - a), np.nan), S
cc.classify = classify
rng = np.random.default_rng(11); k = 3_000_000
print('step %.5f: c=%.6f h=%.6f L=%.6f D=%.6f' % (s, cc.cf, cc.hf, cc.Lf, cc.Df))
for bias in (False, True):
    rep, lowgap, nmax, bmn, zmid = cc.mixed_returns(rng, k, corner_bias=bias)
    print('  mixed returns (%s): %s ; lower: min(n_e-D-2n_m)=%.2e max n_m=%.5f zero-tag middles %d' %
          ('corner' if bias else 'uniform', rep, lowgap if lowgap is not None else float('nan'), nmax or 0, zmid))
print('  new middle between two old points: %d' % cc.two_old_endpoints(rng, k))
bad, same, cmt = cc.three_new(rng, k); print('  new-new-new violations: %d (of %d base-midpoint rows)' % (bad, same))
