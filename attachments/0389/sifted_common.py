r"""Shared helpers for the sifted tests: F_{3^b} squaring table, and closed forms of the 0386 family at true scale
(K = floor(L0^2/(16 log_3 L0)), d1 = ceil(log_3(32 K^4)), b = floor(L0/log 3), as in 0386)."""
import numpy as np, mpmath as mp
mp.mp.dps = 80
L3 = mp.log(3)
IRR = {2: [1, 0, 1], 3: [2, 2, 0, 1]}  # x^2+1 ; x^3+2x+2  (low->high coefficients, monic)

def gf_square_table(b):
    q = 3**b; irr = IRR[b]; sq = np.zeros(q, dtype=np.int64)
    for e in range(q):
        a = [(e // 3**i) % 3 for i in range(b)]
        prod = [0]*(2*b - 1)
        for i in range(b):
            for j in range(b): prod[i+j] = (prod[i+j] + a[i]*a[j]) % 3
        for deg in range(2*b - 2, b - 1, -1):           # reduce mod irr
            c = prod[deg]
            if c:
                for i in range(b + 1): prod[deg - b + i] = (prod[deg - b + i] - c*irr[i]) % 3
        sq[e] = sum(prod[i]*3**i for i in range(b))
    return sq


def row(L0, verbose=True, Kover=None):
    L0 = mp.mpf(L0)
    K = int(mp.floor(L0**2/(16*mp.log(L0)/L3))) if Kover is None else Kover
    d1 = int(mp.ceil(mp.log(32*mp.mpf(K)**4)/L3)); b = int(mp.floor(L0/L3))
    lMH = d1*L3; MH = mp.e**lMH; lam = MH/mp.mpf(K)**4
    la = 2*mp.log(K) - lMH - b*L3                       # log alpha
    L = mp.log(2) - la
    x = mp.e**(-K*lMH)                                  # M_H^-K
    la1 = mp.log(-mp.expm1(K*mp.log1p(-x)))             # log alpha1 exactly
    C1 = (mp.log(2) - la1)/L**2
    a1 = -mp.expm1(K*mp.log1p(-x))
    th = K*x*mp.e**((K - 1)*mp.log1p(-x))/a1         # = K (M^K-1)^(K-1)/(M^(K^2) alpha1), no cancellation
    sig = (1 - mp.mpf(K)**-2 + lam)/(1 - mp.mpf(2)**-10)
    F0 = 1 + th**2*(MH - 1)/mp.mpf(K)**4
    f_one = 1 + th*(lam*K - mp.mpf(1)/K)                # f1 = g2 where N_zero = 1 (smallest heavy value)
    f_zero = 1 - th/K
    P0 = mp.e**(K*K*mp.log1p(-1/MH))                    # P(N_zero(y) = 0)
    light = P0*f_zero**2                                # E h g2 when every N_zero>=1 point is above M
    res = {}
    for v, lo, c4 in (('ff', 1 + mp.mpf(2)**-3, 2), ('gen', 1 + mp.mpf(2)**-7, 2**8)):
        spp = max(1 + mp.mpf(2)**-9, sig/8)
        ok_sig = lo <= sig <= mp.e**(-la); ok4 = F0 <= c4*sig
        caseB = {}
        for j in (14,):
            Mt = mp.mpf(2)**j*sig
            caseB[j] = bool(f_one > Mt and f_zero <= Mt and light < spp and F0 - light > (1 - mp.mpf(2)**-9)*sig - spp)
        tstar = (1 - mp.mpf(2)**-11)*spp - 1
        res[v] = (ok_sig, ok4, caseB, tstar, spp)
    tstar = res['ff'][3]
    Cs = (MH - 1)**2/(MH*lMH - MH + 1)
    LB = tstar*mp.mpf(K)**6/(th**2*Cs)
    LBg = L3/9*mp.mpf(K)**2*d1
    logG = (K*K*d1 + 2*b)*L3
    incr = MH/mp.mpf(K)**2 + 1 - mp.mpf(K)**-2
    out = dict(L0=L0, K=K, d1=d1, b=b, lam=lam, L=L, C1=C1, sig=sig, F0=F0, f_one=f_one, light=light, res=res,
               tstar=tstar, lam9=tstar >= lam/9, LB=LB, LBg=LBg, logG=logG, incr=incr)
    if verbose:
        r = res['ff']; g = res['gen']
        print(f"L0={mp.nstr(L0,8)}: K={K}, d1={d1}, b={b}, lambda={mp.nstr(lam,5)}, L={mp.nstr(L,10)}, "
              f"C1 needed={mp.nstr(C1,6)}, sigma'={mp.nstr(sig,6)}, F(0)={mp.nstr(F0,6)}")
        print(f"    ff: sigma' admissible {r[0]}, hyp4 {r[1]}, Case B at M=2^14 sigma': {r[2][14]};"
              f"  gen: {g[0]}, {g[1]}, {g[2][14]}")
        print(f"    f1 on N_zero=1: {mp.nstr(f_one,6)} (2^14 sigma' = {mp.nstr(2**14*sig,6)}); E h g2 = {mp.nstr(light,6)} < sigma''={mp.nstr(r[4],5)}")
        print(f"    t* = (1-2^-11)sigma''-1 = {mp.nstr(tstar,6)}; Gemini's t* >= lambda/9 = {mp.nstr(lam/9,6)}: {tstar >= lam/9}")
        print(f"    corrected LB/L^3 = {mp.nstr(LB/L**3,6)}; Gemini's LB/L^3 = {mp.nstr(LBg/L**3,6)}; log|G|/L^3 = {mp.nstr(logG/L**3,6)}; "
              f"LB/(L^4/log L) = {mp.nstr(LB*mp.log(L)/L**4,5)}; increment on V (codim d1={d1}) = {mp.nstr(incr,6)}x")
    return out

