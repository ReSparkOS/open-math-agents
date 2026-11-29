"""Independent check of board 0109 (Constant-density-quadratic-primal.md), written from the statement only.
Moments: nu(S)/rho^|S| = sum over k in {-2..2}^S with sum k = 0 and sum i*k_i = 0 (mod p) of prod c_k,
c_0 = 1, c_{+-1} = 1, c_{+-2} = -1/2.  L(X_S) = nu(S) if S has no nonconstant 3-AP (mod p), else 0.
Checks: (a) raw 3-AP moments vanish; (b) every legal moment of size s lies in [rho^s, 256 rho^s];
(c) local laws on every <=4-site set are nonnegative (inclusion-exclusion); (d) the degree-2 Gram matrix
G[A,B] = L(X_{A u B}) (|A|,|B| <= 2, Boolean) is PSD: smallest eigenvalue of D G D, D = rho^(-|A|/2)."""
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
p = int(sys.argv[1]); RHO = Fr(1, 10000)
C = {0: Fr(1), 1: Fr(1), -1: Fr(1), 2: Fr(-1, 2), -2: Fr(-1, 2)}
def nu_ratio(S):
    tot = Fr(0)
    for ks in itertools.product((-2, -1, 0, 1, 2), repeat=len(S)):
        if sum(ks) != 0: continue          # |sum| <= 8 < p, so integer zero (p > 13)
        if sum(i * k for i, k in zip(S, ks)) % p: continue
        pr = Fr(1)
        for k in ks: pr *= C[k]
        tot += pr
    return tot
def has_ap(S):
    for a, b, c in itertools.permutations(S, 3):
        if (a + c - 2 * b) % p == 0: return True
    return False
sites = range(p)
mom = {(): Fr(1)}
for s in range(1, 5):
    for S in itertools.combinations(sites, s):
        if s >= 3 and has_ap(S):
            mom[S] = Fr(0); continue
        mom[S] = nu_ratio(S) * RHO ** s
# (a) raw AP moments
ap_raw = [nu_ratio(S) for S in itertools.combinations(sites, 3) if has_ap(S)]
print('p=%d: raw 3-AP moments: %d sets, max |nu/rho^3| = %s' % (p, len(ap_raw), max(abs(x) for x in ap_raw)))
# (b) legal moment range
bad = [(S, v) for S, v in mom.items() if S and v != 0 and not (RHO ** len(S) <= v <= 256 * RHO ** len(S))]
legal_zero = [S for S, v in mom.items() if S and v == 0 and not (len(S) >= 3 and has_ap(S))]
print('   legal moments outside [rho^s, 256 rho^s]: %d ; legal sets with zero moment: %d' % (len(bad), len(legal_zero)))
# (c) local laws on all 4-sets (and smaller sets are marginals of these)
negmass = 0; minmass = None
for T in itertools.combinations(sites, 4):
    for r in range(0, 5):
        for S in itertools.combinations(T, r):
            rest = [t for t in T if t not in S]; m = Fr(0)
            for j in range(0, len(rest) + 1):
                for U in itertools.combinations(rest, j):
                    m += (-1) ** j * mom[tuple(sorted(S + U))]
            if m < 0: negmass += 1
            if S and (minmass is None or m < minmass): minmass = m
print('   local laws on 4-sets: negative masses %d (min nonzero-pattern mass %.3e)' % (negmass, float(minmass)))
# (d) Gram matrix PSD with diagonal scaling
idx = [()] + [(i,) for i in sites] + list(itertools.combinations(sites, 2))
n = len(idx); G = np.zeros((n, n))
for a, A in enumerate(idx):
    for b, B in enumerate(idx):
        U = tuple(sorted(set(A) | set(B)))
        G[a, b] = float(mom[U] / RHO ** Fr(0)) * float(RHO) ** (-(len(A) + len(B)) / 2)
w = np.linalg.eigvalsh(G)
print('   Gram matrix %dx%d (scaled): smallest eigenvalue %.6f, largest %.3f' % (n, n, w[0], w[-1]))
# Margin claimed on paper: L(P^2) >= rho^2 (1/4 - 540 rho - 79872 rho^2) sum b_ij^2; on the pair block of D G D this
# says the Schur complement over pairs is >= (1/4 - ...) in the scaled units.
