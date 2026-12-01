"""U1b int test (a): integer-like regime, G = Z/N with N prime (Bohr sets B1=...=B7=G as in the finite-field form).
Algebraic spike: the quadratic Bohr set U = {x : (x^2 mod N) < delta N}  (Bohr-set analogue of the quadric).
Question 1 (visibility): for endpoint B, P(y) = |U cap (y+B)|/|B|. A heavy spike needs P(y) >> delta on a set of y
  of measure 2^-O(L). We measure mu{y : P(y) >= h delta} for h = 2, 4, 8, 16 and several endpoint shapes:
  interval [0,K), random set, linear Bohr set {||b theta/N|| < eta}, the quadratic Bohr set itself (aligned),
  and a 'square-root progression' {s t : 0 <= t < K} with s^2 = 1 mod N (s = 1, i.e. an interval, plus a random s).
Question 2 (structured R): R = U cap I, I = [0, N/2^j) an interval. Then R is visible to intervals, but
  the spike correlation Phi(nu) = sum_xi |f1^(xi)|^2 nu^(xi) (A = R, A1 = A2 = B; exact for A1 = A2, nu^ >= 0)
  is stable under nu = (mu_X o mu_X)^(24) for X = an interval: we report Phi(nu)/Phi(delta_0) against |X|.
All numbers exact up to float FFT error (~1e-12 relative). Small N: this measures trends only.
"""
import numpy as np, math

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

rng = np.random.default_rng(142)
def corr_counts(U, B):        # P(y) = |U cap (y+B)| / |B|  =  sum_b U(y+b) / |B|
    return np.real(np.fft.ifft(np.fft.fft(U)*np.conj(np.fft.fft(B))))/B.sum()

def endpoints(N, beta):
    K = max(2, int(beta*N)); x = np.arange(N)
    out = {}
    I = np.zeros(N); I[:K] = 1; out['interval'] = I
    R = (rng.random(N) < beta).astype(float); out['random'] = R
    th = int(rng.integers(1, N)); out['linear Bohr'] = (np.abs(((x*th) % N)/N - 0.5) > 0.5 - beta/2).astype(float)
    out['quadratic Bohr (aligned)'] = (((x*x) % N) < beta*N).astype(float)
    s = int(rng.integers(2, N)); P = np.zeros(N); P[(s*np.arange(K)) % N] = 1; out['dilated interval'] = P
    return out

def visibility(N, delta=1/64, beta=1/64):
    x = np.arange(N); U = (((x*x) % N) < delta*N).astype(float)
    rows = []
    for name, B in endpoints(N, beta).items():
        P = corr_counts(U, B); P[0] = 0      # y = 0 excluded (B itself may sit in U)
        r = P/delta
        rows.append((name, float(r.max()), [float((r >= h).mean()) for h in (2, 4, 8, 16)]))
    return rows

def structured_R(N, j=6, delta=1/64, Kfrac=1/4096):
    x = np.arange(N); U = (((x*x) % N) < delta*N)
    I = x < N//2**j; A = (U & I).astype(float)
    K = max(2, int(Kfrac*N)); B = np.zeros(N); B[:K] = 1
    mA = A/A.mean(); mB = B/B.mean()
    f1hat = (np.fft.fft(mA)/N)*np.conj(np.fft.fft(mB)/N)  # f1 = mu_A * mu_{-B}; hats in E-normalisation
    base = (np.abs(f1hat)**2).sum()
    out = []
    for Xlen in [1, 4, 16, 64, 256, 1024, 4096, 16384]:
        X = np.zeros(N); X[:Xlen] = 1
        nuhat = np.abs(np.fft.fft(X/X.sum()))**48
        out.append((Xlen, float((np.abs(f1hat)**2*nuhat).sum()/base), math.log(N/Xlen)))
    # heavy level of f1 on its support
    f1 = np.real(np.fft.ifft(f1hat*N))     # back to values
    return float(A.mean()), float(f1.max()), out

if __name__ == '__main__':
    print("== Q1 visibility: max_{y!=0} P(y)/delta and mu{y: P(y)/delta >= 2,4,8,16}, delta = beta = 1/64 ==")
    for e in [16, 18, 20, 22]:
        N = prime_near(2**e)
        print(f"N = {N}")
        for name, mx, meas in visibility(N):
            print(f"   {name:26s} max {mx:7.2f}   measures {['%.2e' % m for m in meas]}")
    print("== Q2 structured R = U cap [0, N/64), interval endpoint |B| = N/4096: Phi(nu)/Phi(0) for X = [0, |X|) ==")
    for e in [18, 20, 22]:
        N = prime_near(2**e)
        a, f1max, out = structured_R(N)
        print(f"N = {N}: density of R = {a:.2e}, max f1 = {f1max:.1f}")
        for Xlen, ratio, cost in out:
            print(f"   |X| = {Xlen:6d}: Phi ratio {ratio:.4f}, cost log(N/|X|) = {cost:.2f}")
