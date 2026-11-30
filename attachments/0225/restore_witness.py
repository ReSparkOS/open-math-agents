"""Explicit forcing rows for 0223: for sampled restored points y (tag-01 notch triangle; zero crop slice), find TRUE
lower-tier points x (old polygon) and z (one-bit sheet) of my model at the verified notched parameters with
x + z = 2y mod 1. Such a row has y as its middle, so y cannot sit at the top height tier."""
import sys, numpy as np
sys.argv = ['flatL_check.py', '153/265', '35/702', 'none']
exec(open('flatL_check.py').read().split("if mode ==")[0].replace('E = 1e-7; XI = 2 * E', 'E = 1e-12; XI = 2 * E'))
Lq = 153 / 265; D = 9 / 848; HN = 1 / 365; EP = 1e-12; CROPX = Lq / 2 + D
def lower(X1, X2):
    old, new, t1, t2, *_ = classify(X1 % 1.0, X2 % 1.0)
    zero = new & (t1 == 0) & (t2 == 0); o01 = new & (t1 == 0) & (t2 == 1)
    new = new & ~(zero & ((X1 % 1.0) <= CROPX)) & ~(o01 & (2 * (X1 % 1.0) + (X2 % 1.0) < 7 / 4 - Lq / 2 + EP / 2 + HN))
    return old, new, t1, t2
rng = np.random.default_rng(3)
def restored(kind, k):
    out = []
    while sum(len(o) for o in out) < k:
        a = rng.uniform(0, .5, 50 * k); n = rng.uniform(0, .4, 50 * k); b = Lq - a - n
        if kind == 'notch':
            ok = (a - n > .5 - 2 * HN + EP) & (n > EP) & (b > 0); X1 = (1 - a) / 2; X2 = (1 - b + 1) / 2
        else:
            X1 = (1 - a) / 2; X2 = (1 - b) / 2; _, new, t1, t2, *_ = classify(X1, X2); ok = new & (t1 == 0) & (t2 == 0) & (X1 <= CROPX)
        out.append(np.stack([X1[ok], X2[ok]], 1))
    return np.concatenate(out)[:k]
for kind in ('notch', 'crop'):
    Y = restored(kind, 400); found = 0; ex = None
    for y in Y:
        w = (2 * y) % 1.0
        X = rng.uniform(0, 1, (200000, 2)); old, *_ = lower(X[:, 0], X[:, 1]); X = X[old]
        Z = (w - X) % 1.0; _, newz, tz1, tz2 = lower(Z[:, 0], Z[:, 1]); hit = newz & (tz1 + tz2 == 1)
        if hit.any():
            found += 1
            if ex is None: i = np.argmax(hit); ex = (tuple(np.round(X[i], 5)), tuple(np.round(y, 5)), tuple(np.round(Z[i], 5)), 'z tag (%d,%d)' % (tz1[i], tz2[i]))
    print('%s: %d of %d restored points have an explicit row (old x, restored middle y, one-bit z) of true lower-tier points; example x, y, z = %s' % (kind, found, len(Y), ex), flush=True)
