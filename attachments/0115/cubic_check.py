"""Independent brute-force value of L(P^2)/rho for the cubic witness of A-cubic-square-breaks-the-signed-Fourier-extension.md:
P = X_0 (C_{1,1}/2 + C_{2,1} + C_{2,-1}),  C_{r,t} = (1/(p rho^2)) sum_j X_j X_{rj+t} - 1,
L(X_S) = rho^|S| sum_{k in {-2..2}^S, sum k = 0, sum s k_s = 0 mod p} prod c_k   (S progression-free), else 0; Boolean reduction."""
import sys, itertools
from fractions import Fraction as Fr
from functools import lru_cache
p = int(sys.argv[1]); rho = Fr(sys.argv[2])
c = {0: Fr(1), 1: Fr(1), -1: Fr(1), 2: Fr(-1, 2), -2: Fr(-1, 2)}
def has_ap(S):
    return any((a + b - 2 * m) % p == 0 for a, b in itertools.combinations(S, 2) for m in S if m != a and m != b)
@lru_cache(maxsize=None)
def L(S):                                   # S: sorted tuple of distinct sites
    if len(S) >= 3 and has_ap(S): return Fr(0)
    tot = Fr(0)
    for ks in itertools.product((-2, -1, 0, 1, 2), repeat=len(S)):
        if sum(ks) != 0 or sum(s * k for s, k in zip(S, ks)) % p: continue
        pr = Fr(1)
        for k in ks: pr *= c[k]
        tot += pr
    return tot * rho ** len(S)
feats = [(Fr(1, 2), 1, 1), (Fr(1), 2, 1), (Fr(1), 2, -1)]          # (weight, r, t): weight * X_j X_{rj+t}
terms = [(w, (j % p, (r * j + t) % p)) for w, r, t in feats for j in range(p)]
K = 1 / (p * rho * rho)
def Lmon(*parts):
    return L(tuple(sorted(set(x for part in parts for x in part))))
# P = X0 * (K * sum_terms w X_a X_b - 5/2);  P^2 = X0 * (K S - 5/2)^2  (X0^2 = X0)
lin = sum(w * Lmon((0,), ab) for w, ab in terms)
quad = Fr(0)
for w1, ab1 in terms:
    for w2, ab2 in terms:
        quad += w1 * w2 * Lmon((0,), ab1, ab2)
val = K * K * quad - 5 * K * lin + Fr(25, 4) * L((0,))
print('p=%d rho=%s: L(P^2)/rho = %s = %.9f' % (p, rho, val / rho, float(val / rho)))
