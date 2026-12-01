r"""Brute-force check of the niveau Lambda_3 formula (sifted_niveau.py) by exact FFT on F_3^n, n = 6..10."""
import math, sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sifted_niveau as sn
for n in range(6, 11):
    Gs = 3**n; idx = np.arange(Gs); dig = np.array([(idx//3**i) % 3 for i in range(n)])
    n0 = (dig == 0).sum(axis=0)
    lf = sn.logfact(n)
    for m in range(1, n//3 + 1):
        A = (n0 <= m).astype(float); al = A.mean()
        h = np.fft.fftn(A.reshape((3,)*n)).ravel()/Gs
        lam = float(np.real(np.sum(h**3)))/al**3
        # formula
        tot = 0.0
        for a in range(m + 1):
            k = m - a; N = n - a
            for bx in range(min(k, N) + 1):
                for by in range(min(k, N - bx) + 1):
                    rest = N - bx - by
                    cdf = sum(math.comb(rest, j) for j in range(min(k, rest) + 1))/2**rest
                    tot += math.comb(n, a)*(1/9)**a*(8/9)**(n-a)*math.comb(N, bx)*0.25**bx*0.75**(N-bx)*math.comb(N-bx, by)*(1/3)**by*(2/3)**(N-bx-by)*cdf
        print(f"n={n} m={m}: FFT {lam:.10f}  formula {tot/al**3:.10f}")
