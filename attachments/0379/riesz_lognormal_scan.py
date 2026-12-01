"""Finer scan of riesz_lognormal_spike.evaluate: for fixed C1, how large can (D log 5)/L^3 get as D grows?
Heuristic prediction (see notes): D <~ C1 L^2 (L + lam0/2) / lam0 with lam0 = 4 eps^2 D ~ log(s/c^2) >~ 26."""
import math, numpy as np
from riesz_lognormal_spike import evaluate, ok
ws = [0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9]
for C1 in [1, 4]:
    print(f"C1 = {C1}")
    for D in [32000, 128000, 512000, 2000000]:
        best = None
        for w in ws:
            for cexp in [16, 18, 20, 24, 30, 40]:
                for s in [0.14, 0.2, 0.3, 0.5]:
                    r = evaluate(D, w, 2.0**-cexp, s)
                    if ok(r) and r['C1_needed'] <= C1:
                        if best is None or r['cost0']/r['L']**3 > best['cost0']/best['L']**3: best = r
        if best is None: print(f"  D={D}: none"); continue
        b = best; pred = C1*b['L']**2*(b['L'] + b['lam0']/2)/b['lam0']
        print(f"  D={D}: best (D log5)/L^3 = {b['cost0']/b['L']**3:.4f}  [w={b['w']}, c=2^{math.log2(b['c']):.0f}, s={b['s']}, L={b['L']:.1f}, "
              f"lam0={b['lam0']:.1f}, C1need={b['C1_needed']:.2f}, |J|/D={b['J']/D:.2f}];  D / heuristic cap = {D/pred:.3f}")
