"""U1b check 4: an exact Case B input at the 'most acute' intermediate height H ~ alpha^(-1/2)
named in 0366 Sec. 3, with an algebraic (parabola / quadric) spike region.
Finite-field form of Lemma C (B1=..=B7=G).

F = GF(3^b), q = 3^b; K = GF(q^2) (=GF(3^{2b})), Q = q^2. Identify K with F x F as F_3-spaces
(any linear bijection; here: low b base-3 digits, high b digits).
G = K x K (coset index w in the 2nd factor),  V = K x {0},  A1 = A2 = V.
Spike (coset w = 0):  P = union over c in C of the parabola {(x, x^2 + c): x in F}, |C| = m.
   For t = (t1,t2) with t1 != 0: |P cap (P+t)| = m^2 exactly (x^2 - (x-t1)^2 is linear in x).
Background (w != 0): A_w = w*D, D any d-subset of K. Dilation trick: sum_w |wD cap (wD+t)| = d^2-d.
Spike density in V: beta = m/q.  alpha ~ d/Q.  Spike height f1|_V = beta/alpha ~ q (d=m), alpha^(-1/2) ~ q/sqrt(m).
Part 1 brute-forces the formulas for b=2 (q=9) and b=3 (q=27). Part 2 evaluates exactly at true constants.
"""
import math, sys
from fractions import Fraction as Fr
import numpy as np
from paley_coset_caseB import gf_tables

def exact(b, m, d):
    q = 3**b; Q = q*q; Gs = Q*Q
    sizeA = m*q + (Q-1)*d
    al = Fr(sizeA, Gs)
    inter_gen = m*m + d*d - d                    # t in V, t1 != 0
    sig = Fr(inter_gen * Gs, sizeA**2)           # sigma' := R_A there (= inter/(|G| alpha^2))
    # E_{t in V} |A cap (A+t)|: generic (Q-q) points, forbidden t1=0,t2!=0 (q-1 pts), t=0
    # forbidden: spike part q * #{(c,c'): c-c'=t2}; summed over t2 != 0 gives q*m*(m-1)
    tot = (Q-q)*inter_gen + q*m*(m-1) + (q-1)*(d*d-d) + sizeA
    hyp4 = Fr(tot * Gs, Q * sizeA**2)
    beta = Fr(m, q); a0 = Fr(d, Q)
    fV, foff = beta/al, a0/al
    light = (1 - Fr(1, Q))*foff**2
    return dict(q=q, Q=Q, alpha=al, sigma=sig, hyp4=hyp4, fV=fV, foff=foff, light=light,
                min_forbidden_RA=Fr((d*d-d)*Gs, sizeA**2))

def brute(b, m, d, seed=3):
    q = 3**b; Q = q*q
    _, MF = gf_tables(b)        # F mult
    _, MK = gf_tables(2*b)      # K mult
    rng = np.random.default_rng(seed)
    C = rng.choice(q, size=m, replace=False)
    D = rng.choice(np.arange(1, Q), size=d, replace=False)
    addF = lambda x, y: sum((((x//3**i)%3 + (y//3**i)%3) % 3) * 3**i for i in range(b))
    n = 4*b
    A = np.zeros((3,)*n)
    def put(v, w):
        idx = tuple((v//3**i)%3 for i in range(2*b)) + tuple((w//3**i)%3 for i in range(2*b))
        A[idx] = 1.0
    for c in C:
        for x in range(q):
            y = addF(int(MF[x, x]), int(c)); put(x + q*y, 0)
    for w in range(1, Q):
        for z in D: put(int(MK[w, z]), w)
    Vc = np.zeros((3,)*n); Vc[(slice(None),)*(2*b) + (0,)*(2*b)] = 1.0
    Gs = 3**n; ax = tuple(range(n))
    fft, ifft = np.fft.fftn, np.fft.ifftn
    conv = lambda f, g: np.real(ifft(fft(f)*fft(g))) / Gs
    refl = lambda f: np.flip(np.roll(f, -1, axis=ax), axis=ax)
    mu = lambda X: X / X.mean()
    mA, mV = mu(A), mu(Vc)
    RA = conv(refl(mA), mA); F = conv(RA, conv(refl(mV), mV)); f1 = conv(mA, refl(mV))
    e = exact(b, m, d); zero = (0,)*n
    Vmask = Vc > 0
    # generic t in V: t1 != 0 where t1 = low b digits of the first K coordinate
    t1zero = np.zeros((3,)*n, bool); t1zero[(0,)*b + (slice(None),)*(3*b)] = True
    gen = Vmask & ~t1zero
    ok = {
      'refl(f)(x)=f(-x)': np.allclose(refl(mA)[(1,)+(0,)*(n-1)], mA[(2,)+(0,)*(n-1)]),
      'alpha': abs(A.mean() - float(e['alpha'])) < 1e-12,
      'R_A = sigma on generic V': abs(RA[gen] - float(e['sigma'])).max() < 1e-8,
      'R_A >= formula min on forbidden': RA[Vmask & t1zero].min() >= float(e['min_forbidden_RA']) - 1e-8,
      'F(0)=hyp4 formula': abs(F[zero] - float(e['hyp4'])) < 1e-8,
      'F constant on V': abs(F[Vmask] - F[zero]).max() < 1e-8,
      'f1 on V': abs(f1[Vmask] - float(e['fV'])).max() < 1e-6,
      'f1 off V': abs(f1[~Vmask] - float(e['foff'])).max() < 1e-8,
      'E f1^2 = F(0)': abs(np.mean(f1*f1) - F[zero]) < 1e-8,
    }
    return ok

def verdict(b, m, d):
    e = exact(b, m, d); two = Fr(2); s = e['sigma']
    spp = max(1 + two**-9, s/8); M = two**14*s
    L = math.log(2/float(e['alpha']))
    heavy = e['hyp4'] - e['light']
    return {
      'q': e['q'], 'm': m, 'd': d, 'alpha': float(e['alpha']), 'L': L, "sigma'": float(s),
      "sigma' in [1+2^-3,1/alpha]": 1 + two**-3 <= s <= 1/e['alpha'],
      'hyp1 (S has all of V except t1=0 part; mass)': float(1 - Fr(e['q'], e['Q'])),
      'hyp1 >= 1-2^-7': (1 - Fr(e['q'], e['Q'])) >= 1 - two**-7,
      'hyp2 min C1': math.log(2*e['Q'])/L**2,
      'hyp4 <= 2 sigma\'': e['hyp4'] <= 2*s, 'F(0)>=(1-2^-9)sigma\'': e['hyp4'] >= (1-two**-9)*s,
      'H = f1 on V': float(e['fV']), 'M': float(M), 'H > M': e['fV'] > M,
      'f1 off V <= M': e['foff'] <= M,
      'log H / log(1/alpha)': math.log(float(e['fV']))/math.log(1/float(e['alpha'])),
      'Case A holds': e['light'] >= spp,
      'Case B (0367 threshold)': heavy > (1-two**-9)*s - spp,
      'X0=V gives (nu*F)(0)=F(0) >= (1-2^-11)s\'\'': e['hyp4'] >= (1-two**-11)*spp,
      'cost log Q': math.log(e['Q']), 'L^3': L**3,
    }

if __name__ == '__main__':
    print("== Part 1: brute force (formulas) ==")
    for b, m, d in [(2, 2, 2), (2, 3, 4), (3, 2, 2), (3, 5, 7)]:
        ok = brute(b, m, d); print(f"b={b} m={m} d={d}:", "ALL OK" if all(ok.values()) else ok)
        assert all(ok.values())
    print("== Part 2: true constants ==")
    for b, m, d in [(11, 2, 2), (13, 2, 2), (13, 50, 50), (17, 2, 2), (17, 1000, 1000)]:
        print(f"-- b={b} m={m} d={d} --")
        for k, v in verdict(b, m, d).items(): print("  ", k, ":", v)
