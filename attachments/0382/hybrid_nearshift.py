r"""U1b hybrid round: Sidon translates (S2) crossed with interval-subset endpoints (0379), A1 != A2.
G = Z/N, N prime. A = Y + U with U = A1 u A2 (one copy of U at each y in Y). f1 = mu_A * mu_{-A1}, g2 = mu_A * mu_{-A2},
F(0) = E f1 g2, R_A = mu_A o mu_A, R_12 = mu_A1 o mu_A2 (hyp1 weight). Hypothesis versions 'ff' / 'gen' as in 0366
(sigma' >= 1+2^-3 / 1+2^-7, hyp1 mass 1-2^-7 / 1-2^-12, hyp4 <= 2 / 2^8 sigma'), hyp2: mu(A_i) >= exp(-C1 L^2),
L = log(2/alpha), M = 2^14 sigma', sigma'' = max(1+2^-9, sigma'/8), Case B as in 0367.
Families:
  H1 'independent': A1, A2 independent Erdos-Turan Sidon sets (random dilates). f1 near-shift set Y+(U-A1) and g2 near-shift set Y+(U-A2)
     overlap only like random sets.
  H2 'dilate split': A1 = ET Sidon set inside [0, 2p^2), A2 = lambda * (ET Sidon set), Y = mu * (small Sidon set):
     the near-shift sets are disjoint up to accidental coincidences.
  H3 'dense common interval': A1, A2 independent random subsets of density b of one interval [0, K) (0379 shape).
Closed forms (H1/H2, generic): alpha = |Y||U|/N, f1 = g2 = 1/alpha on Y, near-shift values 1/(alpha|A_i|),
  heavy part of F(0) = kappa := N/(|Y||U|^2); light part = 0 (H2) or ~ (near-shift overlap) (H1); R_A = kappa on A1-A2.
Brute force cannot reach the true M (Case B needs |U| > ~2^14), so the brute part checks the formulas with the
heavy/light split taken at f1 > 1/(2 alpha); the true-constant part uses the closed forms.
"""
import math, numpy as np
rng = np.random.default_rng(1421)

def is_prime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1
    return True
def prime_near(n):
    while not is_prime(n): n += 1
    return n
def et(p):
    k = np.arange(p); return 2*p*k + (k*k) % p

def family(name, N, p, nY, b=None, K=None):
    if name == 'H1':
        A1 = (et(p)*int(rng.integers(1, N))) % N; A2 = (et(p)*int(rng.integers(1, N))) % N
        A2 = (A2 + int(rng.integers(1, N))) % N          # both ET sets contain 0; translate so A1, A2 are disjoint
        Y = rng.choice(N, nY, replace=False)
    elif name == 'H2':
        lam, mu = int(rng.integers(1, N)), int(rng.integers(1, N))
        A1 = et(p) % N; A2 = (lam*(et(p) + 1)) % N; Y = (mu*et(nY)[:nY]) % N if is_prime(nY) else (mu*np.arange(nY)**2) % N
    else:
        A1 = np.nonzero(rng.random(K) < b)[0]; A2 = np.nonzero(rng.random(K) < b)[0]; A2 = np.setdiff1d(A2, A1)
        Y = rng.choice(N, nY, replace=False)
    return np.unique(A1), np.unique(A2), np.unique(Y)

def brute(N, A1, A2, Y):
    U = np.union1d(A1, A2)
    A = np.zeros(N); 
    for y in Y: A[(y + U) % N] = 1
    B1 = np.zeros(N); B1[A1] = 1; B2 = np.zeros(N); B2[A2] = 1
    al = A.mean(); mA, m1, m2 = A/al, B1/B1.mean(), B2/B2.mean()
    fA, f1h, f2h = np.fft.rfft(mA), np.fft.rfft(m1), np.fft.rfft(m2)
    inv = lambda z: np.fft.irfft(z, n=N)/N
    RA = inv(np.abs(fA)**2); R12 = inv(f1h*np.conj(f2h)); f1 = inv(fA*np.conj(f1h)); g2 = inv(fA*np.conj(f2h))
    return al, A, RA, R12, f1, g2, U

def hyp1_sigma_max(RA, R12, c1mass):
    w = np.clip(R12, 0, None)/len(R12); w = w/w.sum()
    o = np.argsort(RA); cm = np.cumsum(w[o][::-1])[::-1]
    ok = np.nonzero(cm >= 1 - c1mass - 1e-12)[0]
    return RA[o][ok.max()]/(1 - 2**-10)

def energy(E, N):
    d = ((E[:, None] - E[None, :]) % N).ravel(); _, c = np.unique(d, return_counts=True); return int((c**2).sum())

def report_brute(name, N, A1, A2, Y):
    al, A, RA, R12, f1, g2, U = brute(N, A1, A2, Y)
    F0 = float(np.mean(f1*g2)); hv = (f1 > 0.5/al) & (g2 > 0.5/al)
    heavy = float(np.mean(f1*g2*hv)); light = F0 - heavy
    ka = N/(len(Y)*len(U)**2)
    E = np.nonzero(hv)[0]
    near1 = (f1 > 1e-9) & ~hv; near2 = (g2 > 1e-9) & ~hv
    s_ff = hyp1_sigma_max(RA, R12, 2**-7); s_gen = hyp1_sigma_max(RA, R12, 2**-12)
    print(f"{name}: N={N} |A1|={len(A1)} |A2|={len(A2)} |U|={len(U)} |Y|={len(Y)} alpha={al:.3e}")
    print(f"    F(0)={F0:.4f} heavy={heavy:.4f} (kappa={ka:.4f}) light={light:.4f}; |E|={len(E)} (|Y|={len(Y)}), "
          f"energy(E)={energy(E, N)} vs Sidon value {2*len(E)**2-len(E)}")
    print(f"    near-shift overlap: |near1 & near2| = {int((near1 & near2).sum())} of |near1| = {int(near1.sum())}; "
          f"largest sigma' with hyp1: ff {s_ff:.4f}, gen {s_gen:.4f}; hyp4 needs sigma' >= F0/2 = {F0/2:.4f} (ff), F0/256 (gen)")
    return dict(F0=F0, heavy=heavy, light=light, ka=ka, s_ff=s_ff, s_gen=s_gen)

def true_constants(U, Y, kappa_target=None):
    """H2 closed forms at true constants: N = kappa |Y| |U|^2, |A_i| = |U|/2."""
    out = []
    for v, lo, c4, mass in [('ff', 1 + 2**-3, 2, 2**-7), ('gen', 1 + 2**-7, 2**8, 2**-12)]:
        ka = kappa_target; N = ka*Y*U**2; al = Y*U/N; L = math.log(2/al)
        smax = ka/(1 - 2**-10); smin = max(lo, ka/c4)
        s = smax; M = 2**14*s; spp = max(1 + 2**-9, s/8)
        near_val = 1/(al*U/2)
        caseB = (smin <= smax) and (M < 1/al) and (near_val <= M) and (0 < spp) and (ka > (1 - 2**-9)*s - spp)
        C1 = math.log(2*N/U)/L**2           # hyp2: mu(A_i) = U/(2N) >= exp(-C1 L^2)
        cost = math.log(N)                   # X0 = {0}
        out.append((v, L, C1, caseB, cost, cost/L**3, cost/(C1*L**2 + 2*L)))
    return out

if __name__ == '__main__':
    print("== Part 1: brute force (formulas; heavy/light split at f1, g2 > 1/(2 alpha)) ==")
    N = prime_near(4000037)
    for name, kw in [('H1', dict(p=31, nY=5)), ('H2', dict(p=31, nY=5)), ('H2', dict(p=43, nY=3)),
                     ('H3', dict(p=0, nY=5, b=0.02, K=4000)), ('H3', dict(p=0, nY=5, b=0.1, K=4000))]:
        A1, A2, Y = family(name, N, **{k: v for k, v in kw.items() if k in ('p', 'nY', 'b', 'K')})
        report_brute(name, N, A1, A2, Y)
    print("== Part 2: H3 profile: light / heavy against b^2 K (common interval, A1 != A2) ==")
    for b in [0.005, 0.01, 0.02, 0.05]:
        A1, A2, Y = family('H3', N, 0, 5, b=b, K=8000)
        r = report_brute(f'H3 b={b}', N, A1, A2, Y)
    print("== Part 3: H2 at true constants (closed forms; light = 0 exactly in generic position) ==")
    for U, Y, ka in [(2**16, 2**4, 16.0), (2**20, 2**10, 16.0), (2**30, 2**40, 64.0), (2**40, 2**60, 1024.0), (2**60, 2**120, 2.0**20)]:
        for v, L, C1, caseB, cost, r3, rfl in true_constants(U, Y, ka):
            print(f"   |U|=2^{int(math.log2(U))} |Y|=2^{int(math.log2(Y))} kappa={ka:g} [{v}]: L={L:.1f}, Case B={caseB}, "
                  f"Y Sidon possible (|Y| <= kappa|U|^2): {Y <= ka*U*U}, C1 needed={C1:.3f}, cost of X0={{0}} = log N = {cost:.1f}, cost/L^3 = {r3:.4f}, cost/(C1 L^2 + 2L) = {rfl:.3f}, cost/(4L) = {cost/(4*L):.3f}")
