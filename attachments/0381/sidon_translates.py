r"""U1b Sidon test S2: heavy shifts at a Sidon set Y, endpoints a Sidon-like set X, A = union of y + X_y.
G = Z/N, N prime. A1 = A2 = X. X_y subset of X of relative density h (h = 1: full translates).
Lemma C hypotheses, both versions in 0366 with every Bohr set = G:
  'ff'  : sigma' >= 1+2^-3, hyp1 mass >= 1-2^-7, hyp4 <= 2 sigma'     (finite-field / Raghavan Lemma 3.3 form)
  'gen' : sigma' >= 1+2^-7, hyp1 mass >= 1-2^-12, hyp4 <= 2^8 sigma'  (general form, Raghavan Lemma 4.5)
  S threshold (1-2^-10) sigma', M = 2^14 sigma', sigma'' = max(1+2^-9, sigma'/8), Case B as in 0367.
Closed forms (generic position: X has distinct differences, y + x distinct, (Y-Y) and (X-X) meet only at 0; h = 1):
  alpha = |Y||X|/N, kappa := N/(|Y||X|^2).
  f1 = 1/alpha on Y (heavy set E = Y);  f1 = 1/(alpha|X|) = kappa on Y + (X-X)\{0} ('near shifts'); 0 elsewhere.
  F(0) = E f1^2 = kappa + kappa (1 - 1/|X|);  heavy part kappa, near-shift part kappa (1 - 1/|X|).
  R_A = kappa on (X-X)\{0}, which carries R_X-mass 1 - 1/|X|; so hyp1 forces (1-2^-10) sigma' <= kappa.
  Then light >= kappa(1-1/|X|) >= sigma'' whenever sigma' >= 1+2^-7: Case A, for every admissible sigma'.
Part 1 checks the closed forms by brute force (FFT) on Z/N with random X, Y (generic position verified).
Part 2 scans h < 1 by brute force: near-shift mass / heavy mass stays >= (1 - 1/|X|)/h.
Part 3 evaluates the closed forms at true constants (large N) and lists, per version, which condition fails.
"""
import math, numpy as np
rng = np.random.default_rng(1420)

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

def et_sidon(p):
    """Erdos-Turan Sidon set {2pk + (k^2 mod p) : 0 <= k < p} in Z, p prime; Sidon in Z/N once N > 4p^2."""
    k = np.arange(p); return 2*p*k + (k*k) % p

def generic_sets(N, nX, nY):
    """X: Erdos-Turan Sidon set with p = nX (prime), dilated by a random unit; Y: Sidon set of small size spread by a
    random large step. Genericity (Y-Y vs X-X) is not forced; brute force below measures the deviation."""
    X = (et_sidon(nX) * int(rng.integers(1, N))) % N
    while True:
        Y = rng.choice(N, nY, replace=False)
        dY = ((Y[:, None] - Y[None, :]) % N)[~np.eye(nY, dtype=bool)]
        if len(np.unique(dY)) == len(dY): break
    dX = ((X[:, None] - X[None, :]) % N)[~np.eye(nX, dtype=bool)]
    assert len(np.unique(dX)) == len(dX), "X not Sidon mod N"
    return X, Y

def brute(N, X, Y, h=1.0):
    A = np.zeros(N); B = np.zeros(N); B[X] = 1
    for y in Y:
        keep = X if h >= 1 else X[rng.random(len(X)) < h]
        A[(y + keep) % N] = 1
    al, be = A.mean(), B.mean()
    mA, mB = A/al, B/be
    fA, fB = np.fft.rfft(mA), np.fft.rfft(mB)
    inv = lambda z: np.fft.irfft(z, n=N)/N
    RA = inv(np.abs(fA)**2); RX = inv(np.abs(fB)**2)
    f1 = inv(fA*np.conj(fB))                      # f1(y) = E_x mu_A(x) mu_B(x - y)
    return al, be, RA, RX, f1

def verdict(al, be, RA, RX, f1, version):
    lo, c1mass, c4 = (1 + 2**-3, 2**-7, 2.0) if version == 'ff' else (1 + 2**-7, 2**-12, 2.0**8)
    F0 = float(np.mean(f1*f1)); N = len(f1)
    w = RX/N                                       # R_X-mass of each shift (sums to 1)
    order = np.argsort(RA)                         # hyp1 mass at threshold t: mass of {RA >= t}
    # largest sigma' with hyp1: need mass{RA >= (1-2^-10) s} >= 1 - c1mass
    ra_sorted = RA[order]; cm = np.cumsum(w[order][::-1])[::-1]   # cm[i] = mass of RA >= ra_sorted[i]
    idx = np.searchsorted(-cm[::-1], -(1 - c1mass))               # find last i with cm[i] >= 1-c1mass
    ok_i = np.nonzero(cm >= 1 - c1mass - 1e-12)[0]
    s_hyp1 = ra_sorted[ok_i.max()]/(1 - 2**-10) if ok_i.size else 0.0
    s_min = max(lo, F0/c4); s_max = min(s_hyp1, 1/al)
    res = dict(F0=F0, sigma_hyp1_max=s_hyp1, sigma_min=s_min, sigma_max=s_max, feasible=s_min <= s_max)
    best = None
    if s_min <= s_max:
        for s in np.linspace(s_min, s_max, 400):
            M = 2**14*s; spp = max(1 + 2**-9, s/8)
            heavy = float(np.mean((f1*f1)*(f1 > M))); light = F0 - heavy
            B = (light < spp) and (heavy > (1 - 2**-9)*s - spp)
            if best is None or B: best = dict(sigma=s, heavy=heavy, light=light, spp=spp, M=M, caseB=B)
            if B: break
    res['probe'] = best
    return res

def closed(N, nX, nY):
    al = nY*nX/N; ka = N/(nY*nX**2)
    return dict(alpha=al, kappa=ka, F0=ka*(2 - 1/nX), heavy=ka, near=ka*(1 - 1/nX), f1_near=ka, f1_heavy=1/al)

if __name__ == '__main__':
    print("== Part 1: closed forms vs brute force (h = 1) ==")
    for N0, nX, nY in [(200003, 61, 5), (1000003, 127, 8), (4000037, 251, 4)]:
        N = prime_near(N0); X, Y = generic_sets(N, nX, nY)
        al, be, RA, RX, f1 = brute(N, X, Y)
        c = closed(N, nX, nY)
        heavy_set = f1 > 0.5/al
        near = (f1 > 0.5*c['f1_near']) & ~heavy_set
        print(f"N={N} |X|={nX} |Y|={nY}: alpha {al:.3e} (closed {c['alpha']:.3e}); F(0) {np.mean(f1*f1):.6f} (closed {c['F0']:.6f}); "
              f"heavy {np.mean(f1*f1*heavy_set):.6f} (closed {c['heavy']:.6f}); near {np.mean(f1*f1*near):.6f} (closed {c['near']:.6f}); "
              f"|E| = {heavy_set.sum()} (= |Y|); R_A on X-X: min {RA[(RX > 1.5) & (np.arange(N) != 0)].min():.4f} max {RA[(RX > 1.5) & (np.arange(N) != 0)].max():.4f} (kappa {c['kappa']:.4f})")
        for v in ('ff', 'gen'):
            r = verdict(al, be, RA, RX, f1, v)
            print(f"    [{v}] F0={r['F0']:.4f}, largest sigma' allowed by hyp1 = {r['sigma_hyp1_max']:.4f}, sigma' range [{r['sigma_min']:.4f}, {r['sigma_max']:.4f}] feasible={r['feasible']}, "
                  f"probe: {('Case B' if r['probe']['caseB'] else 'not Case B') if r['probe'] else 'none'}"
                  + (f" (light {r['probe']['light']:.4f} vs sigma'' {r['probe']['spp']:.4f}; M = {r['probe']['M']:.0f} vs 1/alpha = {1/al:.0f})" if r['probe'] else ""))
        # additive energy of the heavy set E = Y (Sidon): E(E) = 2|E|^2 - |E|
        E = np.nonzero(heavy_set)[0]; d = ((E[:, None] - E[None, :]) % N).ravel()
        _, cnt = np.unique(d, return_counts=True)
        print(f"    additive energy of E: {int((cnt**2).sum())} = 2|E|^2 - |E| = {2*len(E)**2 - len(E)} (Sidon)")
    print("== Part 2: h < 1 (random X_y in X): near-shift mass / heavy mass vs (1-1/|X|)/h ==")
    N = prime_near(1000003); X, Y = generic_sets(N, 127, 8)
    for h in [1.0, 0.5, 0.25, 0.1]:
        al, be, RA, RX, f1 = brute(N, X, Y, h)
        hs = f1 > 0.5*h/al
        nearm = float(np.mean(f1*f1*(~hs)))
        print(f"   h={h}: heavy {np.mean(f1*f1*hs):.5f}, rest {nearm:.5f}, ratio {nearm/np.mean(f1*f1*hs):.3f}, (1-1/|X|)/h = {(1-1/127)/h:.3f}")
    print("== Part 3: closed forms at true constants ==")
    for nX, nY, logN in [(2**16, 4, 40), (2**20, 16, 50), (2**30, 2**10, 80), (2**40, 2**20, 120)]:
        N = 2.0**logN; c = closed(N, nX, nY); ka = c['kappa']
        for v, lo, c4 in [('ff', 1 + 2**-3, 2), ('gen', 1 + 2**-7, 2**8)]:
            smax = min(ka/(1 - 2**-10), 1/c['alpha']); smin = max(lo, c['F0']/c4)
            reasons = []
            if smin > smax: reasons.append(f"no admissible sigma' (hyp1 needs sigma' <= kappa/(1-2^-10) = {ka/(1-2**-10):.3g}, hyp4/range need >= {smin:.3g})")
            else:
                spp_min = max(1 + 2**-9, smin/8)
                if c['near'] >= spp_min: reasons.append(f"Case A for every admissible sigma': light >= near-shift part {c['near']:.4g} >= sigma'' {spp_min:.4g}")
                if 2**14*smin >= 1/c['alpha']: reasons.append("Case B empty (2^14 sigma' >= 1/alpha)")
            L = math.log(2/c['alpha'])
            print(f"   |X|=2^{int(math.log2(nX))} |Y|=2^{int(math.log2(nY))} N=2^{logN}: alpha={c['alpha']:.3g}, L={L:.1f}, kappa={ka:.4g}, "
                  f"C1 needed={math.log(2*N/nX)/L**2:.3f}; [{v}] " + "; ".join(reasons))
