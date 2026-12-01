"""U1b Sidon test S1 and the hyp1 capacity test.
S1: G = F_q^2 (q odd prime), endpoints A1 = A2 = P = {(x, x^2)} (a Sidon set), A = union over c in C of P + (0, c).
  Exact: for s = (d, t), d != 0: |P cap (P+s)| = 1, so R_P = 1 there and P - P = {d != 0} U {0};
  |A cap (A+s)| = |C|^2 for d != 0, so R_A = 1 on the support of R_P off 0.
  f1(0, c) = 1/alpha for c in C (heavy set E = {0} x C, Sidon inside the line if C is Sidon).
  hyp1 needs R_A >= (1-2^-10) sigma' on mass >= 1-2^-7 (ff) or 1-2^-12 (gen) of R_P; R_P puts mass 1/q at 0,
  so sigma' <= 1/(1-2^-10) < 1+2^-7: hyp1 fails for every sigma' in both versions.
Capacity test (any A): E_s R_A(s) = 1 and R_A >= 0, so S = {R_A >= (1-2^-10) sigma'} has mu(S) <= 1/((1-2^-10) sigma').
  Hence hyp1 is impossible for every A unless the R_12-mass of the top 1/((1-2^-10) sigma') fraction of shifts
  reaches 1 - 2^-7 (ff) or 1 - 2^-12 (gen). We compute this capacity exactly (FFT) for endpoint shapes in Z/N.
"""
import itertools, math, numpy as np
rng = np.random.default_rng(5)

def s1_brute(q, C):
    pts = [(x, x*x % q) for x in range(q)]
    A = np.zeros((q, q)); P = np.zeros((q, q))
    for (x, y) in pts:
        P[x, y] = 1
        for c in C: A[x, (y + c) % q] = 1
    mu = lambda Z: Z/Z.mean()
    f = lambda Z: np.fft.fft2(Z)
    inv = lambda Z: np.real(np.fft.ifft2(Z))/(q*q)
    mA, mP = mu(A), mu(P)
    RA = inv(np.abs(f(mA))**2); RP = inv(np.abs(f(mP))**2); f1 = inv(f(mA)*np.conj(f(mP)))
    al = A.mean()
    d_nz = np.ones((q, q), bool); d_nz[0, :] = False
    ok = (np.allclose(RA[d_nz], 1) and np.allclose(RP[d_nz], 1) and np.allclose(RP[0, 1:], 0)
          and all(abs(f1[0, c] - 1/al) < 1e-6 for c in C))
    w = RP/(q*q)
    best = 0.0
    for sig in np.linspace(1, 1/al, 2000):
        mass = w[RA >= (1 - 2**-10)*sig].sum()
        if mass >= 1 - 2**-12: best = sig
    return ok, al, best

def capacity(R12, frac):
    w = np.sort(R12)[::-1]/len(R12); k = int(math.floor(frac*len(R12)))
    return float(w[:k].sum())

def is_prime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1
    return True

if __name__ == '__main__':
    print("== S1 (parabola endpoints, Sidon heavy set in a line) ==")
    for q, C in [(11, [0, 1, 3]), (13, [0, 1, 4, 6]), (31, [0, 1, 3, 7, 12])]:
        ok, al, best = s1_brute(q, C)
        print(f"q={q} C={C}: closed forms exact: {ok}; largest sigma' with hyp1 (gen, 1-2^-12) = {best:.5f}; "
              f"1/(1-2^-10) = {1/(1-2**-10):.5f}; needed >= 1+2^-7 = {1+2**-7:.5f}")
    print("== Capacity test for endpoint shapes in Z/N (independent of A) ==")
    N = 1000003
    x = np.arange(N)
    shapes = {}
    for eta in [1/64, 1/8]:
        shapes[f'quadratic Bohr eta={eta}'] = (((x*x) % N) < eta*N)
        th = int(rng.integers(2, N))
        shapes[f'quadratic Bohr (theta) eta={eta}'] = (((th*x % N)*x % N) < eta*N)
    shapes['quadratic Bohr cap interval N/4'] = (((x*x) % N) < N/64) & (x < N//4)
    shapes['random density 1/64'] = rng.random(N) < 1/64
    shapes['Sidon-ish random |B|=500'] = np.isin(x, rng.choice(N, 500, replace=False))
    shapes['interval N/64 (control)'] = x < N//64
    shapes['interval 0.49N (control)'] = x < int(0.49*N)
    for name, B in shapes.items():
        B = B.astype(float); mB = B/B.mean()
        R12 = np.fft.irfft(np.abs(np.fft.rfft(mB))**2, n=N)/N
        cff = capacity(R12, 1/((1 - 2**-10)*(1 + 2**-3))); cgen = capacity(R12, 1/((1 - 2**-10)*(1 + 2**-7)))
        print(f"   {name:34s} min R12 {R12.min():.4f}  capacity ff {cff:.5f} (need {1-2**-7:.5f}): {cff >= 1-2**-7};  "
              f"gen {cgen:.6f} (need {1-2**-12:.6f}): {cgen >= 1-2**-12}")
