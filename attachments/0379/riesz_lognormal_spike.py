"""U1b int test (b): a structured spike R that endpoints of the 0305 shape CAN see.
Function model on G = (Z/5)^D (p = 5, so phi(x) = 4 if x = 0 else -1; everything depends on zero-counts).
  phi = 0305's phi_j at p = 5.  Spike profile r(x) = prod_j (1 + w' phi(x_j)),  endpoint profile b(x) = prod_j (1 + w phi(x_j)).
  A has density alpha * [(1-c) + c r(x)] (random background plus a small, steep Riesz-type spike); A1 = A2 = B ~ b.
  (Optionally R sits inside the cone {sum x_j^2 = 0}; by the 0376 Gauss-sum bound the cone only rescales by 1/p,
   up to errors of size p^2 g^D, so it is left out of the model.)
Exact identities (Fourier, eps := w w'):
  f1(y) = g2(y) = (1-c) + c prod_j (1 + eps phi(y_j)),   F(0) = E f1^2 = 1 - c^2 + c^2 (1+4 eps^2)^D,
  R_A(t) = 1 - c^2 + c^2 prod_j (1 + w'^2 phi(t_j)),     t = b - b' has law prod_j (1 + w^2 phi(t_j)).
Finite-field form of Lemma C (0366): sigma' in [1+2^-3, 1/alpha], hyp1 mass >= 1-2^-7 with S threshold (1-2^-10) sigma',
  hyp4 F(0) <= 2 sigma', Case A iff E f1^2 1{f1 <= M} >= sigma'', M = 2^14 sigma'.
Set realisation (as in 0305: random sets with truncated profiles; ASSUMED, not checked here):
  alpha * c * max retained r <= 1, retained = zero-count below the 1 - 2^-40 quantile under the spike's own law;
  endpoint cost log(2/beta) ~ log 2 + max retained log b (same quantile rule under its own law).
Cost of X0: X0 = {0} costs D log 5; the best coordinate subgroup X_J = {x_j = 0 on J} gives
  (nu*F)(0) = 1 + c^2 ((1+4 eps^2)^|J| - 1)  (exact in the model, nu-hat = 1 on X_J^perp).
"""
import math
import numpy as np
from math import log

_LG = {}
def _lgtab(D):
    if D not in _LG:
        t = np.zeros(D+2); t[2:] = np.cumsum(np.log(np.arange(1, D+1)))   # t[k+1] = log k!
        _LG[D] = t
    return _LG[D]
def binom_logpmf(D, q):
    k = np.arange(D+1); t = _lgtab(D)
    return t[D+1] - t[k+1] - t[D-k+1] + k*log(q) + (D-k)*log(1-q)
def lse(a):
    m = a.max(); return m + log(np.exp(a - m).sum())
def quantile_k(D, q, tail=2**-40):
    lp = binom_logpmf(D, q); cdf = np.cumsum(np.exp(lp - lse(lp)))
    return int(np.searchsorted(cdf, 1 - tail))

def evaluate(D, w, c, s):
    eps = math.sqrt((math.exp(math.log1p(s/c**2)/D) - 1)/4)
    wp = eps/w
    if wp > 0.9 or w > 0.9: return None        # positivity of 1 + w phi needs w < 1 at p = 5
    F0 = 1 - c**2 + c**2*(1 + 4*eps**2)**D
    sig = max(1 + 2**-3, F0/2)
    spp = max(1 + 2**-9, sig/8); M = 2**14*sig
    k = np.arange(D+1)
    lp_t = binom_logpmf(D, (1 + 4*w**2)/5)
    logprod = k*math.log1p(4*wp**2) + (D-k)*math.log1p(-wp**2)
    inS = np.logaddexp(math.log(1 - c**2), 2*math.log(c) + logprod) >= math.log((1 - 2**-10)*sig)
    hyp1 = float(np.exp(lp_t[inS] - lse(lp_t)).sum()) if inS.any() else 0.0
    lp_y = binom_logpmf(D, 0.2)
    lf_sp = k*math.log1p(4*eps) + (D-k)*math.log1p(-eps)
    logf1 = np.logaddexp(math.log(1 - c), math.log(c) + lf_sp)
    lw = lp_y - lse(lp_y) + 2*logf1
    hv = logf1 > math.log(M)
    heavy = float(np.exp(lw[hv]).sum()) if hv.any() else 0.0
    light = float(np.exp(lw[~hv]).sum())
    caseA = light >= spp; caseB = heavy > (1 - 2**-9)*sig - spp
    kq = quantile_k(D, (1 + 4*wp)/5)
    logr_max = kq*math.log1p(4*wp) + (D-kq)*math.log1p(-wp)
    log_alpha = min(-(logr_max + math.log(1/c)), math.log(0.5))
    L = math.log(2) - log_alpha
    kb = quantile_k(D, (1 + 4*w)/5)
    endpoint_cost = math.log(2) + kb*math.log1p(4*w) + (D-kb)*math.log1p(-w)
    target = (1 - 2**-11)*spp
    need = (target - (1 - c**2))/c**2
    J = math.ceil(math.log(need)/math.log1p(4*eps**2)) if need > 1 else 0
    return dict(D=D, w=w, wp=wp, c=c, s=s, eps=eps, F0=F0, sigma=sig, hyp1=hyp1, hyp1_ok=hyp1 >= 1 - 2**-7,
                hyp4_ok=F0 <= 2*sig, sig_ok=math.log(sig) <= -log_alpha, heavy=heavy, light=light,
                caseA=caseA, caseB=caseB, L=L, endpoint_cost=endpoint_cost, C1_needed=endpoint_cost/L**2,
                J=J, costJ=J*math.log(5), cost0=D*math.log(5), lam0=4*eps**2*D)

def ok(r): return bool(r) and r['hyp1_ok'] and r['hyp4_ok'] and r['sig_ok'] and r['caseB'] and not r['caseA']

if __name__ == '__main__':
    for D in [2000, 8000, 32000, 128000, 512000]:
        rows = []
        for w in [0.06, 0.1, 0.15, 0.2, 0.3, 0.45, 0.6, 0.8]:
            for cexp in [12, 16, 20, 24, 30, 40]:
                for s in [0.25, 0.5, 1.0]:
                    r = evaluate(D, w, 2.0**-cexp, s)
                    if ok(r): rows.append(r)
        print(f"D={D}: {len(rows)} feasible grid points (hyp1, hyp4, sigma' range, Case B, not Case A)")
        for C1 in [1, 4, 16]:
            feas = [r for r in rows if r['C1_needed'] <= C1]
            if not feas: print(f"   C1<={C1}: none"); continue
            r = max(feas, key=lambda r: r['cost0']/r['L']**3)
            print(f"   C1<={C1}: w={r['w']} w'={r['wp']:.4f} c=2^{math.log2(r['c']):.0f} s={r['s']} hyp1={r['hyp1']:.5f} "
                  f"heavy={r['heavy']:.4f} light={r['light']:.5f} L={r['L']:.1f} logcost(B)={r['endpoint_cost']:.0f} "
                  f"C1need={r['C1_needed']:.2f} |J|={r['J']} (|J|/D={r['J']/D:.2f}) Dlog5={r['cost0']:.0f} "
                  f"L^3={r['L']**3:.0f} (D log5)/L^3={r['cost0']/r['L']**3:.3f} lam0={r['lam0']:.1f}")
