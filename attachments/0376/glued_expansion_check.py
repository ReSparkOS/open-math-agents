"""Check the Gauss-sum expansion used in glued_riesz_quadric.py against brute force,
and check the split of N(y) into: lam'=0 part (=Z/p), lam=-lam' part (|.| <= 4w/p^2 for y != 0),
and the rest (|.| <= ((p-1)^2/p^2) g^D)."""
import itertools, numpy as np
from glued_riesz_quadric import e, phi, g_max
rng = np.random.default_rng(7)
for p, D, w in [(11, 3, 0.3), (13, 3, 0.2), (7, 4, 0.4), (5, 5, 0.25)]:
    b = np.arange(p); wt1 = 1 + w*phi(b, p)
    pts = np.array(list(itertools.product(range(p), repeat=D)))
    wt = np.prod(1 + w*phi(pts, p), axis=1); U = (pts**2).sum(1) % p == 0
    Gs = p**D; g = g_max(p, w)
    fac = lambda lam, lamp, yj: np.mean(wt1*e(lam*b*b + lamp*(yj+b)**2, p))
    Z_char = sum(np.prod([fac(l, 0, 0) for _ in range(D)]) for l in range(p)).real / p
    ok = abs(Z_char - (wt*U).sum()/Gs) < 1e-12
    worst_mid = 0; worst_rest = 0
    for y in pts[rng.choice(len(pts), 40, replace=False)]:
        if not y.any(): continue
        N_b = (wt*U*(((pts+y)**2).sum(1) % p == 0)).sum()/Gs
        tot = 0; mid = 0; rest = 0
        for l in range(p):
            for lp in range(p):
                t = np.prod([fac(l, lp, int(yj)) for yj in y]) / p**2
                tot += t
                if lp != 0 and (l + lp) % p == 0: mid += t
                elif lp != 0: rest += t
        ok &= abs(tot.real - N_b) < 1e-12
        worst_mid = max(worst_mid, abs(mid)/(4*w/p**2)); worst_rest = max(worst_rest, abs(rest)/(((p-1)**2/p**2)*g**D))
    print(f"p={p} D={D} w={w}: expansion exact: {ok}; max |mid|/(4w/p^2) = {worst_mid:.3f} (<=1); max |rest|/bound = {worst_rest:.3f} (<=1)")
