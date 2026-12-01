r"""U1b round 6: Case B with log|G| >> L^3, endpoints = dense random subsets of two different subgroups.
Versions 'ff'/'gen' of 0366 (0367 threshold/reflection), all Bohr sets = G, M = 2^14 sigma',
sigma'' = max(1+2^-9, sigma'/8); hyp2 read as mu(A_i) >= exp(-C1 L^2), L = log(2/alpha); C1 reported.
Part 1 (brute, F_3^12): the design suggested for this round. H1 = <e0..e5>, H2 = <e5..e10> (H1 cap H2 = <e5>),
        A1, A2 random density-1/2 subsets of H1, H2; A = Y + (A1 u A2) with |Y| = 3.
Part 2 (brute, F_3^12): E1 (Paley coset input, 0372) padded by F_3^6 with random endpoints:
        G = F_27^2 x F_3^6, A' = A x F_3^6, A1' = random 1/2-subset of H1 = V x W1, A2' = random 1/2-subset of
        H2 = V x W2, W1 = {w0 = 0}, W2 = {w1 = 0}. Compared with the subgroup endpoints H1, H2 exactly.
Part 3 (true constants): the same family at q = 3^21 .. 3^31 with padding F_3^m, m chosen so log|G| / L^3 = 10 ..
        10^4. Values for subgroup endpoints are exact (rational, from paley_coset_caseB.exact_quantities); random
        endpoints move f1, g2 pointwise by at most Delta (Hoeffding + union bound, failure prob eta = 2^-40), so
        F, the heavy and light parts and both hyp4 pairings move by at most 2 Delta, hyp1 is exact.
"""
import math, numpy as np
from fractions import Fraction as Fr
from paley_coset_caseB import gf_tables, exact_quantities

rng = np.random.default_rng(1426)
fft, ifft = np.fft.fftn, np.fft.ifftn

def tools(shape):
    n = len(shape); Gs = int(np.prod(shape)); ax = tuple(range(n))
    conv = lambda f, g: np.real(ifft(fft(f)*fft(g)))/Gs
    refl = lambda f: np.flip(np.roll(f, -1, axis=ax), axis=ax)
    return conv, refl, Gs

def analyse(A, B1, B2, label, split=None, K=None):
    conv, refl, Gs = tools(A.shape)
    al = A.mean(); mA, m1, m2 = A/al, B1/B1.mean(), B2/B2.mean()
    RA = conv(refl(mA), mA); R12 = conv(refl(m1), m2); R11 = conv(refl(m1), m1); R22 = conv(refl(m2), m2)
    f1 = conv(mA, refl(m1)); g2 = conv(mA, refl(m2))
    F = conv(RA, R12); zero = (0,)*A.ndim
    F0 = float(np.mean(f1*g2))
    w = np.clip(R12, 0, None); w = w/w.sum()
    o = np.argsort(RA, axis=None); RAs = RA.ravel()[o]; cm = np.cumsum(w.ravel()[o][::-1])[::-1]
    smax = {v: RAs[np.nonzero(cm >= 1 - c - 1e-12)[0].max()]/(1 - 2**-10) for v, c in (('ff', 2**-7), ('gen', 2**-12))}
    thr = split if split is not None else 0.5/al
    hv = f1 > thr; heavy = float(np.mean(f1*g2*hv)); light = F0 - heavy
    h4 = (float(np.sum(RA*R11))/Gs, float(np.sum(RA*R22))/Gs)
    out = dict(alpha=al, F0=F0, Fcheck=float(F[zero]), heavy=heavy, light=light, smax=smax, hyp4=h4, f1=f1, g2=g2, F=F)
    print(f"{label}: |G|=3^{A.ndim} alpha={al:.4e} F(0)={F0:.5f} (R_A*R_12 at 0: {F[zero]:.5f}); split f1 > {thr:.3f}: "
          f"heavy={heavy:.5f} light={light:.5f}")
    print(f"    largest sigma' allowed by hyp1: ff {smax['ff']:.4f}, gen {smax['gen']:.4f}; <R_A,R_11>={h4[0]:.4f}, "
          f"<R_A,R_22>={h4[1]:.4f}; mu(A1)={B1.mean():.3e}, mu(A2)={B2.mean():.3e}")
    if K is not None:
        dev = float(np.abs(F[K] - F[zero]).max())
        print(f"    F on K = H1+H2 (cost log(|G|/|K|) = {math.log(Gs/K.sum()):.3f}): max |F(x)-F(0)| = {dev:.3e} (F(0) = {F[zero]:.4f})")
        out['Kdev'] = dev
    for v, lo, c4 in (('ff', 1 + 2**-3, 2), ('gen', 1 + 2**-7, 2**8)):
        s_hi = min(smax[v], 1/al); s_lo = max(lo, max(F0, *h4)/c4)
        res = 'no admissible sigma\''
        if s_lo <= s_hi:
            res = 'Case A for all admissible sigma\''
            for s in np.linspace(s_lo, s_hi, 400):
                spp = max(1 + 2**-9, s/8)
                if light < spp and heavy > (1 - 2**-9)*s - spp: res = f"Case B at sigma' = {s:.4f} (light {light:.4f} < sigma'' {spp:.4f})"; break
        print(f"    [{v}] sigma' range [{s_lo:.4f}, {s_hi:.4f}]: {res}")
    return out

def part1(lo2=5, hi2=11, nY=3):
    print(f"== Part 1: suggested design in F_3^12 (H1 = <e0..e5>, H2 = <e{lo2}..e{hi2-1}>, |Y| = {nY}) ==")
    n = 12; shp = (3,)*n
    idx = np.indices(shp).reshape(n, -1).T
    inH1 = np.all(idx[:, 6:] == 0, axis=1); inH2 = np.all(idx[:, [i for i in range(12) if not lo2 <= i < hi2]] == 0, axis=1)
    B1 = (inH1 & (rng.random(len(idx)) < 0.5)).reshape(shp).astype(float)
    B2 = (inH2 & (rng.random(len(idx)) < 0.5) & ~inH1).reshape(shp).astype(float)
    U = np.nonzero((B1 + B2).ravel())[0]
    Y = rng.choice(len(idx), nY, replace=False)
    A = np.zeros(len(idx))
    for y in Y:
        pts = (idx[U] + idx[y]) % 3
        A[np.ravel_multi_index(pts.T, shp)] = 1
    A = A.reshape(shp)
    K = np.all(idx[:, [i for i in range(12) if not (i < 6 or lo2 <= i < hi2)]] == 0, axis=1).reshape(shp)
    r = analyse(A, B1, B2, "P1 suggested design", K=K)
    over = int(((r['f1'] > 1e-9) & (r['g2'] > 1e-9) & (r['f1'] <= 0.5/r['alpha'])).sum())
    print(f"    near-shift overlap: {over} points where f1 and g2 are both positive but not heavy; "
          f"{int(((r['f1'] > 1e-9) & (r['f1'] <= 0.5/r['alpha'])).sum())} f1 near-shift points")

def part2(beta=0.5):
    print("== Part 2: E1 (q = 27, d = 1) padded by F_3^6, random endpoints in V x W1, V x W2 ==")
    a, d, m = 3, 1, 6; q, MUL = gf_tables(a)
    D = rng.choice(np.arange(1, q), size=d, replace=False)
    sq = set(int(MUL[x, x]) for x in range(1, q))
    base = np.zeros((3,)*(2*a))
    def put(w, v): base[tuple((v // 3**i) % 3 for i in range(a)) + tuple((w // 3**i) % 3 for i in range(a))] = 1
    for v in sq: put(0, v)
    for w in range(1, q):
        for x in D: put(w, int(MUL[w, x]))
    A = np.multiply.outer(base, np.ones((3,)*m))
    shp = A.shape; n = len(shp)
    idx = np.indices(shp).reshape(n, -1).T
    inV = np.all(idx[:, a:2*a] == 0, axis=1)
    H1 = inV & (idx[:, 2*a] == 0); H2 = inV & (idx[:, 2*a+1] == 0)
    K = inV.reshape(shp)
    S1 = H1.reshape(shp).astype(float); S2 = H2.reshape(shp).astype(float)
    B1 = (H1 & (rng.random(len(idx)) < beta)).reshape(shp).astype(float)
    B2 = (H2 & (rng.random(len(idx)) < beta)).reshape(shp).astype(float)
    e = exact_quantities(q, d)
    split = float((e['f_on_V'] + e['f_off'])/2)
    print(f"    exact (unpadded E1 formulas): sigma' = {float(e['sigma']):.5f}, F(0) = {float(e['F0']):.5f}, heavy = {float(e['heavy']):.5f}, "
          f"light = {float(e['light']):.5f}; f1 on V = {float(e['f_on_V']):.3f}, off V = {float(e['f_off']):.4f}")
    r0 = analyse(A, S1, S2, "P2 subgroup endpoints H1, H2", split=split, K=K)
    r1 = analyse(A, B1, B2, "P2 random endpoints (density 1/2)", split=split, K=K)
    print(f"    random vs subgroup endpoints: max|f1 - f1^0| = {np.abs(r1['f1'] - r0['f1']).max():.4e}, "
          f"max|F - F^0| = {np.abs(r1['F'] - r0['F']).max():.4e}")

def part3(beta=0.5, eta_log2=-40):
    print("== Part 3: true constants (E1 data exact; random endpoints within Hoeffding margin Delta) ==")
    for a, target in [(21, 2), (21, 4), (25, 2), (31, 4)]:
        q = 3**a; d = int(math.isqrt(q // (4*(target - 1))))
        e = exact_quantities(q, d); s = e['sigma']; spp = max(1 + Fr(1, 512), s/8); M = 2**14*s
        al = float(e['alpha']); L = math.log(2/al)
        for ratio in [10, 100, 10**4]:
            logG = ratio*L**3; m = max(1, math.ceil((logG - 2*a*math.log(3))/math.log(3)))
            logG = (2*a + m)*math.log(3)
            logH1 = a*math.log(3) + (m - 1)*math.log(3)
            ln2eta = math.log(4) + logG - eta_log2*math.log(2) + math.log(2)   # ln(2/eta'), eta' = eta/(4|G|)
            log_t = 0.5*(math.log(ln2eta/2) - logH1)
            t = math.exp(log_t); logDelta = math.log(2) + log_t - math.log(al) - math.log(beta - t); Delta = math.exp(logDelta)
            F0 = float(e['F0']); heavy = float(e['heavy']); light = float(e['light'])
            h4_11 = float(e['hyp4'])        # <R_A, R_ii> for subgroup endpoints: sigma'(1-1/q') + R_A(0)/q' with q' = q here
            ok = {
              "sigma' in [1+2^-3, 1/alpha]": 1 + 2**-3 <= float(s) <= 1/al,
              'hyp1 (exact)': True,
              'hyp4 ff': max(F0, h4_11) + 2*Delta <= 2*float(s),
              'Case A fails': light + 2*Delta < float(spp),
              'Case B': heavy - 2*Delta > float((1 - Fr(1, 512))*s - spp),
              'spike heavy / off-V light': float(e['f_on_V']) - Delta > float(M) >= float(e['f_off']) + Delta,
              'X0 = K works': F0 - 2*Delta >= (1 - 2**-11)*float(spp),
            }
            C1 = math.log(2*3*q/beta)/L**2
            print(f"   a={a} d={d} sigma'={float(s):.4f} L={L:.2f} C1={C1:.4f}: m={m}, log|G|={logG:.4g}, "
                  f"log|G|/L^3={logG/L**3:.4g} (C1={C1:.4f}), log Delta={logDelta:.4g}; all ok: {all(ok.values())}; "
                  f"cost of X0 = K = V x F_3^m: log(3q) = {math.log(3*q):.2f}, cost/L^3 = {math.log(3*q)/L**3:.5f} (C1={C1:.4f})")
            if not all(ok.values()): print("      ", ok)

if __name__ == '__main__':
    part1(); part1(3, 9, 3); part1(3, 9, 1); part2(); part3()
