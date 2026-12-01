"""U1b check 2: convolution conventions and the reflection noted in 0367, by brute force on Z/N.
Conventions (as in 0366): (f*g)(x)=E_y f(y)g(x-y), (f o g)(x)=E_u f(u)g(u+x), mu_X=1_X/mu(X).
Checks: F(0) = <mu_A o mu_A, mu_A1 o mu_A2 (reflected)> = E_y f1(y) g2(y), g2=mu_A*mu_{-A2},
and that 0366's f2 = mu_{-A}*mu_{A2} is g2(-y), so E f1*f2 differs in general."""
import numpy as np
rng = np.random.default_rng(142)
def conv(f, g):   # E_y f(y) g(x-y)
    return np.real(np.fft.ifft(np.fft.fft(f)*np.fft.fft(g))) / len(f)
def refl(f): return np.roll(f[::-1], 1)
worst = 0; diffs = []
for trial in range(200):
    N = int(rng.integers(31, 400)) | 1
    def rs(p):
        s = rng.random(N) < p
        if not s.any(): s[0] = True
        return s.astype(float)
    A, A1, A2 = rs(0.2), rs(0.3), rs(0.3)
    mu = lambda X: X / X.mean()
    mA, m1, m2 = mu(A), mu(A1), mu(A2)
    RA = conv(refl(mA), mA)            # mu_{-A}*mu_A = mu_A o mu_A
    R12 = conv(refl(m1), m2)           # mu_A1 o mu_A2
    F = conv(RA, R12)
    f1 = conv(mA, refl(m1)); g2 = conv(mA, refl(m2)); f2_0366 = conv(refl(mA), m2)
    F0 = F[0]
    worst = max(worst, abs(F0 - np.mean(f1*g2)), abs(F0 - np.mean(RA*refl(R12))))
    diffs.append(abs(F0 - np.mean(f1*f2_0366)) / F0)
print("max |F(0) - E f1 g2|, |F(0)-<R_A,R12(-.)>| over 200 random cases:", worst)
print("median relative error if 0366's f2 is used instead:", float(np.median(diffs)))
