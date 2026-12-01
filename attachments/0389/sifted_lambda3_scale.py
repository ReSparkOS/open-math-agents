r"""Exact two-sided bounds for Lambda_3(A)/alpha^3 for parabola-bundle sets on B blocks (Gemini's 0386 family: B = K^2;
projective variant: B = P = m^2+m+1), at true-scale parameters.
Formula (checked against exact FFT Lambda_3 values at four small sizes):
   Lambda_3/alpha^3 = (M^3/B^3) E_{x1+x2+x3=0} sum_{r_i <= n_i} (1 + eta(c_r1 + c_r2 + c_r3)),   n_i = N_zero(x_i),
(in char 3, -(sum c)/2 = sum c).  Every term is in [0, 2]; the term r = (1,1,1) has argument 3 c_1 = 0, so equals 1.
Hence, with Pall = P(n1, n2, n3 >= 1) and E3 = E[n1 n2 n3],
   LOWER = (M^3/B^3) Pall  <=  Lambda_3/alpha^3  <=  (M^3/B^3) (Pall + 2 (E3 - Pall)) = UPPER.
Per block, (x1_e = 0, x2_e = 0, x3_e = 0) has law: all three w.p. 1/M^2; exactly one w.p. (M-1)/M^2 each; none otherwise.
   P(n1 = 0) = (1-1/M)^B; P(n1 = n2 = 0) = (1-1/M)^{2B} (pairwise independent); P(n1=n2=n3=0) = (1-(3M-2)/M^2)^B;
   Pall by inclusion-exclusion;  E3 = B^3/M^3 + B (1/M^2 - 1/M^3)  (distinct blocks independent, equal blocks 1/M^2).
"""
import mpmath as mp, sys
mp.mp.dps = 120

def bounds(B, M):
    """Cancellation-free: Pall = (1-e^a)^3 - e^{3a} expm1(B d), a = B log1p(-1/M),
    d = log1p(-3/M+2/M^2) - 3 log1p(-1/M) = log1p(-2/M) - 2 log1p(-1/M) = -sum_{k>=2} (2^k-2)/(k M^k)."""
    with mp.workdps(int(2*mp.log10(mp.mpf(M))) + 80):
        B = mp.mpf(B); M = mp.mpf(M)
        a = B*mp.log1p(-1/M)
        d = -mp.nsum(lambda k: (2**k - 2)/(k*M**k), [2, mp.inf])
        Pall = (-mp.expm1(a))**3 - mp.e**(3*a)*mp.expm1(B*d)
        E3 = B**3/M**3 + B*(1/M**2 - 1/M**3)
        f = M**3/B**3
        return +(f*Pall), +(f*(Pall + 2*(E3 - Pall))), +(1 + M/B**2 - 1/B)

if __name__ == "__main__":
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    import numpy as np
    from sifted_common import gf_square_table
    def lam3_fft(K, d1, b):   # exact Lambda_3/alpha^3 of the 0386 set by FFT (x, y, -x-y in A)
        nH = K*K*d1; n = nH + 2*b; Gs = 3**n; idx = np.arange(Gs, dtype=np.int64)
        dig = np.array([(idx // 3**(n-1-i)) % 3 for i in range(n)])
        nz = (dig[:nH].reshape(K*K, d1, Gs) == 0).all(axis=1).sum(axis=0)
        tt = sum(dig[nH+i]*3**i for i in range(b)); uu = sum(dig[nH+b+i]*3**i for i in range(b)); sq = gf_square_table(b)
        diff = sum((((uu//3**i) % 3 - (sq[tt]//3**i) % 3) % 3)*3**i for i in range(b))
        A = (diff < nz).astype(float); h = np.fft.fftn(A.reshape((3,)*n)).ravel()/Gs
        return float(np.real(np.sum(h**3)))/A.mean()**3
    print("small sizes: exact FFT value vs the two-sided bounds")
    for (K, d1, b) in [(2, 1, 2), (2, 1, 3), (2, 2, 2), (3, 1, 2)]:
        lo, up, _ = bounds(K*K, 3**d1); print(f"  K={K} d1={d1} b={b}: FFT {lam3_fft(K, d1, b):.6f}; LOWER {mp.nstr(lo,7)}  UPPER {mp.nstr(up,7)}")
    from sifted_common import row
    print("\nGemini 0386 family at true scale (parameters as in 0386):")
    for L0 in [4124, 65574, 10**5, 1048625, 16777276, 10**8, 10**10, 10**15, 10**20, 10**30]:
        o = row(L0, verbose=False); K, d1 = o['K'], o['d1']
        lo, up, lead = bounds(K*K, mp.mpf(3)**d1)
        print(f"  L={mp.nstr(o['L'],8)}: lambda={mp.nstr(o['lam'],6)}; Lambda_3/alpha^3 in [{mp.nstr(lo,12)}, {mp.nstr(up,12)}]; "
              f"1+lambda-1/K^2 = {mp.nstr(lead,12)}")
