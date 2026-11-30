"""Lever 1, part (i): area the variable-cut tile loses to the cap a < 1/2, all other constraints kept.
Exact in a for each n (interval lengths), 1-D midpoint rule in n."""
import sys, math, numpy as np
sys.path.insert(0, '../varcut')
import varcut_check as vc
L, h, T, D, H, K = vc.Lf, vc.hf, vc.Tf, vc.Df, vc.Hf, vc.Kf
def S_bounds(n, acap):
    lo = np.where(n < h, 0.0, n - h + T)
    z = D + 2 * n; E = np.where(z < h, 0.0, np.maximum(0.0, T + z - h))
    guard = np.where(n < K, L - n * (L - E) / z, np.inf)
    hi_noguard = np.minimum(np.full(n.shape, acap), L - n)
    return lo, np.minimum(hi_noguard, guard), hi_noguard
mn = 2_000_000; n = (np.arange(mn) + .5) * (H / mn); dn = H / mn
lo, hi_half, hi_half_ng = S_bounds(n, 0.5)
lo2, hi_free, hi_free_ng = S_bounds(n, 10.0)
base_half = np.clip(hi_half - lo, 0, None).sum() * dn
base_free = np.clip(hi_free - lo, 0, None).sum() * dn
base_free_ng = np.clip(hi_free_ng - lo, 0, None).sum() * dn
print('one-bit base area with a<1/2: %.8f ; without the cap (guard kept): %.8f ; without cap and without guard: %.8f' % (base_half, base_free, base_free_ng))
extra = base_free - base_half; extra_ng = base_free_ng - base_half
print('extra base area per one-bit sheet: %.8f (guard kept), %.8f (guard dropped too)' % (extra, extra_ng))
sel = (hi_free > 0.5) & (hi_free - np.maximum(lo, 0.5) > 0)
print('extension region (guard kept) occupies n in (%.5f, %.5f)' % (n[sel].min(), n[sel].max()) if sel.any() else 'no extension region with the guard kept')
th0 = 0.29624503427
for name, ex in (('guard kept', extra), ('guard dropped', extra_ng)):
    th = th0 + 2 * ex / 4
    print('  two one-bit sheets extended (%s): area %.8f -> coefficient %.6f (now %.6f)' % (name, th, 2 * math.sqrt(math.log2(1 / th)), 2 * math.sqrt(math.log2(1 / th0))))
