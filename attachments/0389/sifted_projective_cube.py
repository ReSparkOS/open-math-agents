r"""Small exact check (FFT) of the 'projective bundle x cube, planted' family.
G = H^P x F_q^2 x F_3^m, H = F_3 (d1 = 1), P = 7 (Fano plane), q = 9.
  A0   = parabola bundle on the 7 blocks (u - t^2 in {c_1..c_{N_zero(x)}}), as in 0386 with K^2 -> P.
  A_*  = union over Fano lines l of {x_e = 0 for e in l}  (any two lines meet).
  A'   = A0 x {0,1}^m          (the cube {0,1}^m is 3AP-free: Lambda_3/alpha^3 = (3/4)^m)
  E    = A_* x F_q^2 x {0}     (endpoints, A1 = A2 = E)
  A''  = A' u (E - s0)         (planting: E lies in A'' + s0, so E = E cap (A'' + s0) is in sifted form)
Checks: alpha, Lambda_3/alpha^3 (FFT) vs the product formula; hyp1 (sigma' from the computed R on the core set);
hyp4; f1 = g2; sifted form; the largest density on any affine hyperplane (codim-1 increment); the X0 bound
  (nu*F)(0) <= (3/2)^m + c C*(M) 3^m sum_w p_P(w)^2 log(|G_A|/|X0^w|),  c = (tau/P)^2,  on random X0 (unplanted A').
"""
import math, sys, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sifted_common import gf_square_table
rng = np.random.default_rng(7)
FANO = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]

def run(m, nX0=40):
    P, d1, b = 7, 1, 2; q = 3**b; MH = 3**d1; nA = P*d1 + 2*b; n = nA + m; Gs = 3**n
    idx = np.arange(Gs, dtype=np.int64); dig = np.empty((n, Gs), dtype=np.int8); t = idx.copy()
    for i in range(n): dig[n-1-i] = t % 3; t //= 3
    zb = (dig[:P*d1].reshape(P, d1, Gs) == 0).all(axis=1); nz = zb.sum(axis=0)
    tt = sum(dig[P*d1+i].astype(np.int64)*3**i for i in range(b)); uu = sum(dig[P*d1+b+i].astype(np.int64)*3**i for i in range(b))
    sq = gf_square_table(b)
    diff = sum((((uu//3**i) % 3 - (sq[tt]//3**i) % 3) % 3)*3**i for i in range(b))
    A0 = diff < nz
    cube = (dig[nA:] != 2).all(axis=0) if m else np.ones(Gs, bool)
    wzero = (dig[nA:] == 0).all(axis=0) if m else np.ones(Gs, bool)
    As = np.zeros(Gs, bool)
    for l in FANO: As |= zb[list(l)].all(axis=0)
    E = As & wzero
    Ap = A0 & cube
    s0 = idx[rng.integers(Gs)]
    sd = np.array([(s0 // 3**(n-1-i)) % 3 for i in range(n)], dtype=np.int64)
    shifted = sum(((dig[i].astype(np.int64) + sd[i]) % 3)*3**(n-1-i) for i in range(n))
    Epl = E[shifted]                          # indicator of E - s0 = {x : x + s0 in E}
    minus = sum(((dig[i].astype(np.int64) - sd[i]) % 3)*3**(n-1-i) for i in range(n))   # index of x - s0
    App = Ap | Epl
    shp = (3,)*n
    fft = lambda f: np.fft.fftn(f.reshape(shp)).ravel()/Gs
    ifft = lambda F: np.real(np.fft.ifftn(F.reshape(shp)).ravel())*Gs
    def full(Aset, tag):
        A = Aset.astype(float); al = A.mean(); e = E.astype(float); ae = e.mean()
        hA = fft(A/al); hE = fft(e/ae); hraw = fft(A)
        RA = ifft(np.abs(hA)**2); R12 = ifft(np.abs(hE)**2); f1 = ifft(hA*np.conj(hE))
        FH = np.abs(hA)**2*np.abs(hE)**2; F0 = float(FH.sum().real)
        lam3 = float(np.real(np.sum(hraw**3)))/al**3
        # hyp1: sigma' = min R_A over support of R12 (= E - E) intersected with {N_zero>=1, w1 != 0}
        w1nz = np.zeros(Gs, bool)
        for i in range(b): w1nz |= dig[P*d1+i] != 0
        core = (R12 > 1e-12) & (nz >= 1) & w1nz
        sig = RA[core].min()/(1 - 2**-10)
        mass = float(np.mean(R12*(RA >= (1 - 2**-10)*sig - 1e-9)))
        h4 = float(np.mean(f1**2))
        sifted = bool(np.all(Aset[minus][E]))      # every e in E has e - s0 in A, i.e. E inside A + s0
        # codim-1 increments: density on coset {gamma.x = j} / alpha = 1 + 2 Re(conj(hA(gamma)) e(j/3)) (F_3)
        best = 1 + 2*np.abs(hA[1:]).max()  # upper envelope; exact max below
        jj = np.exp(2j*np.pi*np.arange(3)/3)
        gi = np.argsort(-np.abs(hA))[1:200]
        exact = max(float(np.max(1 + 2*np.real(np.conj(hA[g])*jj))) for g in gi)
        blk = float(A[zb[0]].mean()/al)
        print(f"[m={m}, {tag}] |G|=3^{n}: alpha={al:.5e}, alpha_E={ae:.3e}, Lambda3/alpha^3={lam3:.6f}, sigma'={sig:.5f}, "
              f"hyp1 mass={mass:.6f} (1-1/q={1-1/q:.6f}), hyp4 ||f1||^2={h4:.5f} vs 2 sigma'={2*sig:.4f}, F(0)={F0:.5f}, "
              f"sifted (E in A+s0)={sifted}")
        print(f"      best codim-1 coset density / alpha = {exact:.5f}; density on block subspace {{x_e=0}} (codim {d1}) / alpha = {blk:.5f}")
        return dict(hA=hA, hE=hE, FH=FH, al=al, lam3=lam3)
    o0 = full(Ap, "unplanted")
    full(App, "planted")
    # A0 alone Lambda3 for the product formula
    a0 = A0.astype(float); lamA0 = float(np.real(np.sum(fft(a0)**3)))/a0.mean()**3
    print(f"      product check: Lambda3(A0)/alpha0^3 * (3/4)^m = {lamA0*(0.75)**m:.6f} vs FFT for A' = {o0['lam3']:.6f}")
    # X0 bound on unplanted product
    hEA = o0['hE']
    # tau = mu_E^ at a weight-1 block character with trivial other parts
    gam = np.zeros(n, np.int64); gam[0] = 1
    g_index = int(sum(gam[i]*3**(n-1-i) for i in range(n)))
    tau = float(np.real(hEA[g_index])); c = (tau/P)**2
    Cs = (MH - 1)**2/(MH*math.log(MH) - MH + 1)
    worst = 0
    GA = 3**nA
    for tr in range(nX0):
        kind = tr % 3
        if kind == 0: X = rng.random(Gs) < rng.choice([0.3, 0.05])
        elif kind == 1: X = (dig[rng.choice(n, size=rng.integers(1, n), replace=False)] == 0).all(axis=0)
        else:
            r = rng.integers(1, n); Mx = rng.integers(0, 3, size=(r, n)); X = ((Mx @ dig.astype(np.int64)) % 3 == 0).all(axis=0)
        if X.sum() == 0: continue
        hX = fft(X/X.mean()); val = float(np.real(np.sum(np.abs(hX)**2*o0['FH'])))
        wkey = idx % 3**m if m else np.zeros(Gs, np.int64)
        cnt = np.bincount(wkey[X], minlength=3**m).astype(float); S = X.sum()
        pw = cnt/S; ell = np.where(cnt > 0, np.log(GA/np.maximum(cnt, 1)), 0)
        bound = 1.5**m + c*Cs*3**m*np.sum(pw**2*ell)
        worst = max(worst, val/bound)
    print(f"      tau = mu_E^(weight-1 block char) = {tau:.6f} (leading order l/P = {3/7:.6f}); X0 bound over {nX0} sets: max (nu*F)(0)/bound = {worst:.4f} (<= 1 ok)")

if __name__ == "__main__":
    for m in (1, 2): run(m)
