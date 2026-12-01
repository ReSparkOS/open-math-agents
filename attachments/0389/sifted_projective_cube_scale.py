r"""True-scale closed forms for the 'projective bundle x cube, planted' family (small sizes checked exactly by
sifted_projective_cube.py). Projective plane PG(2, p0), p0 prime: P = p0^2+p0+1 blocks, lines of size l = p0+1.
d1 = ceil(log_3(32 P^2)) (lambda_P = M/P^2 in [32, 96)), q = 3^b, b = floor(L0/log 3), cube dimension m minimal with
UPPER(Lambda_3(A0)/alpha0^3) (3/4)^m <= 1/4. All quantities with rigorous Bonferroni intervals where they matter.
  alpha0 = P/(M q); alpha' = alpha0 (2/3)^m; alpha_* in [P M^-l - C(P,2) M^-(2l-1), P M^-l]; alpha_E = alpha_* 3^-m.
  tau = mu_E^(weight-1 block char) = (M p0 - 1)/(M-1), p0 = N_e/alpha_*, N_e in [l M^-l + (P-l) M^-(l+1) - C(P,2)M^-(2l-1), l M^-l + (P-l) M^-(l+1)].
  R on E - E (w1 != 0): (1 - 1/P + lambda_P N_zero) (3/2)^m, N_zero >= 1 -> sigma' = (1-1/P+lambda_P)(3/2)^m/(1-2^-10).
  F(0) = (1 + (M-1) tau^2/P)(3/2)^m;  f1 = g2 = (1 + (tau/P)(M N_zero - P)) (3/2)^m on cube points, 0 off the cube.
  X0 bound (unplanted; derivation in the accompanying note):  (nu*F)(0) <= (3/2)^m + c C*(M) 3^m sum_w p(w)^2 log(|G_A|/|X0^w|)
     => log(|G|/|X0|) >= m log 3 + T'/3^m  when T' := ((1-2^-11) sigma'' - (3/2)^m - Delta)/(c C*) >= 3^m,  c = (tau/P)^2,
     Delta = planting perturbation bound on ||F''^ - F'^||_1 = 2 beta F(0) + 2 sqrt(alpha_E F(0))/alpha' + alpha_E/alpha'^2.
Increments: codim 1 (one cube coordinate = 0): factor exactly 3/2 for A'; block {x_e = 0} (codim d1): M/P + 1 - 1/P.
"""
import mpmath as mp, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sifted_lambda3_scale import bounds
mp.mp.dps = 60
L3 = mp.log(3)
JLIST = (14,)   # truncation M = 2^14 sigma' (0366)

def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x*x % n
            if x == n - 1: break
        else: return False
    return True

def nextprime(n):
    n = max(n, 2)
    while not is_prime(n): n += 1
    return n

def row(L0, quiet=False, frac=16):
    L0 = mp.mpf(L0)
    p0 = nextprime(int(mp.floor(L0**2/(frac*mp.log(L0)/L3))))
    P = p0*p0 + p0 + 1; l = p0 + 1
    d1 = int(mp.ceil(mp.log(32*mp.mpf(P)**2)/L3)); b = int(mp.floor(L0/L3))
    lM = d1*L3; M = mp.e**lM; lamP = M/mp.mpf(P)**2
    lo3, up3, _ = bounds(P, M)
    m = 0
    while up3*mp.mpf(0.75)**m > mp.mpf(1)/4: m += 1
    la0 = mp.log(P) - lM - b*L3; la1 = la0 + m*mp.log(mp.mpf(2)/3)   # log alpha'
    Mi = mp.e**(-lM)
    with mp.workdps(int(l*float(lM)/2.3) + 80 if l*float(lM) < 5e5 else 60):
        Ml = mp.e**(-l*lM); M2l = mp.e**(-(2*l - 1)*lM); CP2 = mp.mpf(P)*(P - 1)/2
        as_hi = P*Ml; as_lo = P*Ml - CP2*M2l
        Ne_hi = l*Ml + (P - l)*Ml*Mi; Ne_lo = Ne_hi - CP2*M2l
        p0_lo, p0_hi = Ne_lo/as_hi, Ne_hi/as_lo
        tau_lo, tau_hi = (M*p0_lo - 1)/(M - 1), (M*p0_hi - 1)/(M - 1)
        log_aE_lo = mp.log(as_lo) - m*L3
    L = mp.log(2) - la1
    C1 = (mp.log(2) - log_aE_lo)/L**2
    cube = mp.mpf(1.5)**m
    sig = (1 - mp.mpf(1)/P + lamP)*cube/(1 - mp.mpf(2)**-10)
    F0 = (1 + (M - 1)*tau_hi**2/P)*cube
    spp = sig/8
    f_one = (1 + (tau_lo/P)*(M - P))*cube; f_zero = (1 - tau_lo)*cube
    Pn0 = mp.e**(P*mp.log1p(-Mi)); light = Pn0*(1 - tau_lo)**2*cube
    F0lo = (1 + (M - 1)*tau_lo**2/P)*cube
    alpha_p = mp.e**la1; alpha_E = mp.e**log_aE_lo if log_aE_lo > -1e6 else mp.mpf(0)
    lDelta_terms = []
    # log10 of Delta pieces (alpha_E astronomically small): use logs
    beta_log = log_aE_lo - la1
    t1 = mp.log(2) + beta_log + mp.log(F0); t2 = mp.log(2) + (log_aE_lo + mp.log(F0))/2 - la1; t3 = log_aE_lo - 2*la1
    lDelta = max(t1, t2, t3) + mp.log(3)
    Delta = mp.e**lDelta
    res = {}
    for v, lo, c4 in (('ff', 1 + mp.mpf(2)**-3, 2), ('gen', 1 + mp.mpf(2)**-7, 2**8)):
        okS = lo <= sig <= 1/alpha_p; ok4 = F0 <= c4*sig
        cb = {j: bool(f_one > 2**j*sig and f_zero <= 2**j*sig and light < spp and F0lo - light > (1 - mp.mpf(2)**-9)*sig - spp) for j in JLIST}
        res[v] = (okS, ok4, cb)
    c = (tau_hi/P)**2; Cs = (M - 1)**2/(M*lM - M + 1)
    Tp = ((1 - mp.mpf(2)**-11)*spp - cube - Delta)/(c*Cs)
    LB = m*L3 + Tp/3**m if Tp >= 3**m else mp.mpf('nan')
    logG = (P*d1 + 2*b + m)*L3
    out = dict(p0=p0, P=P, l=l, d1=d1, b=b, m=m, lamP=lamP, L=L, C1=C1, lam3=up3*mp.mpf(0.75)**m, res=res, LB=LB, logG=logG, lDelta=lDelta)
    if not quiet:
        f, g = res['ff'], res['gen']
        print(f"L0={mp.nstr(L0,6)}: p0={p0}, P={P}, d1={d1}, b={b}, m={m}, lambda_P={mp.nstr(lamP,5)}, L={mp.nstr(L,9)}, C1={mp.nstr(C1,5)}, "
              f"Lambda3/alpha^3 <= {mp.nstr(out['lam3'],6)} (A0 alone in [{mp.nstr(lo3,8)}, {mp.nstr(up3,8)}])")
        print(f"    ff: sigma' ok {f[0]}, hyp4 {f[1]}, Case B at M=2^j sigma', j={JLIST}: {[f[2][j] for j in JLIST]}; gen: {g[0]}, {g[1]}, "
              f"{[g[2][j] for j in JLIST]}; tau in [{mp.nstr(tau_lo,8)}, {mp.nstr(tau_hi,8)}] (l/P = {mp.nstr(mp.mpf(l)/P,8)})")
        print(f"    X0 cost >= {mp.nstr(LB,6)} = {mp.nstr(LB/L**3,5)} L^3 (C1 = {mp.nstr(C1,4)}); log|G|/L^3 = {mp.nstr(logG/L**3,5)}; "
              f"log Delta = {mp.nstr(lDelta/mp.log(10),6)} (log10); increments: codim 1 factor 1.5, codim {d1} factor {mp.nstr(M/P + 1 - mp.mpf(1)/P,5)}")
    return out

if __name__ == "__main__":
    for L0 in [10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10, 10**11, 10**12, 10**15, 10**20, 10**30]:
        row(L0)
