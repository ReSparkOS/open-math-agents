"""U1b check 3: an explicit input that satisfies the finite-field form of Lemma C's hypotheses
(0366, Sec. 1, Raghavan Lemma 3.3 version: B1=..=B7=G, mu(B1)=1), falls in Case B
(Case A fails), yet Lemma C's conclusion holds with X0 = V, cost log q = O(L).

G = F x F, F = GF(3^a), a odd (so q = 3^a = 3 mod 4).  V = F x {0}.
A = {(v,0): v a nonzero square}  U  {(v,w): w != 0, v in w*D},  D any d-subset of F.
A1 = A2 = V.
Exactness: Paley: |QR cap (QR+t)| = (q-3)/4 for all t != 0 [KNOWN, Paley 1933; q = 3 mod 4].
Dilation trick: sum_{w!=0} |wD cap (wD+t)| = sum_{u!=0} |D cap (D+u)| = d^2 - d for t != 0.
So R_A is exactly constant on V minus 0.
Part 1: brute force (FFT on F_3^{2a}) for a = 3, 5 checks every formula below.
Part 2: exact rational evaluation at the true constants for large a.
"""
import itertools, math, sys
from fractions import Fraction as Fr
import numpy as np

# ---------- GF(3^a) ----------
def find_irreducible(a):
    def polymod(p, m):  # coefficient lists, low->high, over F3
        p = p[:]
        while len(p) >= len(m):
            c = p[-1] * pow(m[-1], -1, 3) % 3
            sh = len(p) - len(m)
            for i, mc in enumerate(m): p[sh+i] = (p[sh+i] - c*mc) % 3
            while p and p[-1] == 0: p.pop()
            if not p: break
        return p
    for coeffs in itertools.product(range(3), repeat=a):
        f = list(coeffs) + [1]
        if f[0] == 0: continue
        ok = True
        for deg in range(1, a//2 + 1):
            for c2 in itertools.product(range(3), repeat=deg):
                g = list(c2) + [1]
                if not polymod(f, g): ok = False; break
            if not ok: break
        if ok: return f
def gf_tables(a):
    q = 3**a; f = find_irreducible(a)
    digits = lambda x: [(x // 3**i) % 3 for i in range(a)]
    val = lambda ds: sum(c * 3**i for i, c in enumerate(ds))
    def mul(x, y):
        X, Y = digits(x), digits(y); prod = [0]*(2*a-1)
        for i in range(a):
            for j in range(a): prod[i+j] = (prod[i+j] + X[i]*Y[j]) % 3
        for k in range(2*a-2, a-1, -1):
            c = prod[k]
            if c:
                for i in range(a+1): prod[k-a+i] = (prod[k-a+i] - c*f[i]) % 3
        return val(prod[:a])
    M = np.array([[mul(x, y) for y in range(q)] for x in range(q)], dtype=np.int64)
    return q, M

def exact_quantities(q, d):
    """Exact values (normalised, mu(B1)=1) from the closed formulas."""
    G = q*q; nQR = (q-1)//2
    sizeA = nQR + (q-1)*d
    alpha = Fr(sizeA, G)
    inter = Fr(q-3, 4) + d*d - d          # |A cap (A+s)|, s in V, s != 0
    sig = inter / (G * alpha**2)          # R_A(s) on V\{0}: choose sigma' = this
    RA0 = 1/alpha
    hyp4 = ((q-1)*sig + RA0) / q          # <R_A, R_11> = E_{s in V} R_A(s) = F(0)
    beta = Fr(nQR, q); a0 = Fr(d, q)
    f_on_V = beta/alpha; f_off = a0/alpha # f1 = g2, constant on cosets of V
    heavy_part = f_on_V**2 / q; light_part = (1 - Fr(1, q)) * f_off**2
    return dict(alpha=alpha, sigma=sig, RA0=RA0, hyp4=hyp4, f_on_V=f_on_V, f_off=f_off,
                heavy=heavy_part, light=light_part, F0=heavy_part + light_part)

def verdicts(q, d, C1_report=True):
    e = exact_quantities(q, d); s = e['sigma']; two = Fr(2)
    spp = max(1 + two**-9, s/8); M = two**14 * s
    L = math.log(2/float(e['alpha']))
    out = {
      'q': q, 'd': d, 'alpha': float(e['alpha']), 'L': L, "sigma'": float(s),
      "sigma' in [1+2^-3, 1/alpha]": (1 + two**-3 <= s <= 1/e['alpha']),
      'hyp1: <1_S,R12> = 1 (S contains V)': e['RA0'] >= (1 - two**-10)*s,
      'hyp2: min C1 = log(2q)/L^2': math.log(2*q)/L**2,
      'hyp4: <R_A,R_11> <= 2 sigma\'': e['hyp4'] <= 2*s,
      'F(0) formula agrees with hyp4 sum': e['F0'] == e['hyp4'],
      'F(0) >= (1-2^-9) sigma\'': e['F0'] >= (1 - two**-9)*s,
      'f1 on V (spike height H)': float(e['f_on_V']), 'M=2^14 sigma\'': float(M),
      'spike is heavy (H > M)': e['f_on_V'] > M, 'off-V value of f1 <= M': e['f_off'] <= M,
      'light part': float(e['light']), "sigma''": float(spp),
      'Case A holds (light >= sigma\'\')': e['light'] >= spp,
      'Case B (0367 threshold) heavy > (1-2^-9)s\'-s\'\'': e['heavy'] > (1 - two**-9)*s - spp,
      'X0=V conclusion (nu*F)(0)=F(0) >= (1-2^-11)s\'\'': e['F0'] >= (1 - two**-11)*spp,
      'cost log(|G|/|V|)=log q': math.log(q), 'L^3': L**3,
    }
    return out, e

def brute(a, d, seed=1):
    q, MUL = gf_tables(a)
    n = 2*a
    rng = np.random.default_rng(seed)
    D = rng.choice(np.arange(1, q), size=d, replace=False)
    sq = set(int(MUL[x, x]) for x in range(1, q))
    A = np.zeros((q, q), bool)   # A[w, v]
    for v in sq: A[0, v] = True
    for w in range(1, q):
        for x in D: A[w, MUL[w, x]] = True
    V = np.zeros((q, q), bool); V[0, :] = True
    def to_cube(X):   # index (w, v) -> F_3^{2a} array; int digits little-endian
        Y = np.zeros((3,)*n)
        for w in range(q):
            for v in range(q):
                if X[w, v]:
                    idx = tuple((v // 3**i) % 3 for i in range(a)) + tuple((w // 3**i) % 3 for i in range(a))
                    Y[idx] = 1.0
        return Y
    Ac, Vc = to_cube(A), to_cube(V)
    Gs = 3**n
    mu = lambda X: X / X.mean()
    fft, ifft = np.fft.fftn, np.fft.ifftn
    conv = lambda f, g: np.real(ifft(fft(f)*fft(g))) / Gs
    refl = lambda f: f[tuple(np.r_[0, np.arange(2, 0, -1)] for _ in range(n))][np.ix_(*([np.array([0, 2, 1])]*n))] if False else np.flip(np.roll(f, -1, axis=tuple(range(n))), axis=tuple(range(n)))
    # check refl: refl(f)(x) = f(-x)
    mA, mV = mu(Ac), mu(Vc)
    RA = conv(refl(mA), mA); R12 = conv(refl(mV), mV)
    F = conv(RA, R12)
    f1 = conv(mA, refl(mV)); g2 = f1
    e = exact_quantities(q, d)
    Vmask = Vc > 0; zero = (0,)*n
    RA_V = RA[Vmask & (np.arange(Gs).reshape((3,)*n) != 0)]
    checks = {
      'refl sanity': abs(refl(mA)[zero] - mA[zero]) < 1e-12,
      'alpha': abs(Ac.mean() - float(e['alpha'])) < 1e-12,
      'R_A constant on V\\0 and = sigma\'': (abs(RA_V - float(e['sigma'])).max() < 1e-9),
      'R_A(0)=1/alpha': abs(RA[zero] - float(e['RA0'])) < 1e-6,
      'F(0) = formula': abs(F[zero] - float(e['F0'])) < 1e-9,
      'F constant on V': abs(F[Vmask] - F[zero]).max() < 1e-9,
      'f1 on V = H': abs(f1[Vmask] - float(e['f_on_V'])).max() < 1e-6,
      'f1 off V = formula': abs(f1[~Vmask] - float(e['f_off'])).max() < 1e-9,
      'E f1 g2 = F(0)': abs(np.mean(f1*g2) - F[zero]) < 1e-9,
    }
    return q, checks

if __name__ == '__main__':
    print("== Part 1: brute force checks of the closed formulas ==")
    for a, d in [(3, 5), (5, 9), (5, 40)]:
        q, ch = brute(a, d)
        print(f"a={a} q={q} d={d}:", "ALL OK" if all(ch.values()) else ch)
        assert all(ch.values()), ch
    print("== Part 2: exact evaluation at true constants ==")
    for a in [21, 23, 25, 31]:
        q = 3**a
        for target in [2, 4]:   # d chosen so sigma' is about target
            d = int(math.isqrt(q // (4*(target - 1))))
            out, _ = verdicts(q, d)
            print(f"-- a={a}, d={d} --")
            for k, v in out.items(): print(f"   {k}: {v}")
