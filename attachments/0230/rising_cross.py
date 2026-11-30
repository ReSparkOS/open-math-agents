import numpy as np
src = open('rising_rows.py').read().split('k = 3_000_000')[0]
exec(src)
rng = np.random.default_rng(21)
def sample_patch(k):
    out = []
    while sum(len(o) for o in out) < k:
        s = rng.uniform(0, Dq, 4 * k); v = rng.uniform(0, Dq, 4 * k); ok = (v > ETAq) & (v < s) & (s + v < Rq)
        w1 = Aq + s[ok]; w2 = (v[ok] + 1 + Aq - w1) % 1.0; kk = rng.integers(0, 3, ok.sum())
        i = (kk == 2).astype(int); j = (kk == 1).astype(int)
        out.append(np.stack([(w1 + i) / 2, (w2 + j) / 2], 1))
    return np.concatenate(out)[:k]
K = 2_000_000; Mp = sample_patch(K); Ew = sample_new(K)[:, :2]
P = (2 * Mp - Ew) % 1.0
low = lower(P[:, 0], P[:, 1]); okW, *_ = lift_info(P); pat = in_patch(P[:, 0], P[:, 1])
print('rows with an existing-patch middle and a wedge endpoint: other endpoint lower %d, wedge %d, patch %d (of %d sampled pairs)' % (low.sum(), okW.sum(), pat.sum(), K))
