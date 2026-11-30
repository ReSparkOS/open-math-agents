"""Mechanical checks of the two 0241 notes, my own code."""
from fractions import Fraction as Fr
import itertools, math, random, cmath, collections, sys
sys.path.insert(0, '.')
# --- constants
print('11^19 * 7^60 < 15^60:', 11 ** 19 * 7 ** 60 < 15 ** 60, '; bracket^(1/120) =', (11 ** 19 * 7 ** 60 / 15 ** 60) ** (1 / 120))
q = Fr(4, 5); print('E X_h bound (q^2 - 5q/6) =', q * q - Fr(5, 6) * q, '(claimed -2/75)')
print('McDiarmid exponent 2*(2/75)^2/(7/6)^2 =', 2 * Fr(2, 75) ** 2 / Fr(7, 6) ** 2, '(claimed 32/30625)')
print('Hoeffding 2*(1/20)^2 =', 2 * Fr(1, 20) ** 2, '(claimed 1/200)')
print('64000/30625 > 2:', Fr(64000, 30625) > 2, '; 320000/30625 > 10:', Fr(320000, 30625) > 10, '; log 324 < 10:', math.log(324) < 10, '; log 3 < 2:', math.log(3) < 2)
# --- sharp eight-point example: plane x+y+z=0 in F_3^3 minus (1,1,1), encoded x + 9y + 81z
P = [v for v in itertools.product(range(3), repeat=3) if sum(v) % 3 == 0 and v != (1, 1, 1)]
A = sorted(x + 9 * y + 81 * z for x, y, z in P)
S = set(A)
cap = not any((a + c) % 2 == 0 and (a + c) // 2 in S for a in A for c in A if a < c)
def tern(x, n=5): return [(x // 3 ** i) % 3 for i in range(n)]
def oplus(x, h, n=5): return sum(((a + b) % 3) * 3 ** i for i, (a, b) in enumerate(zip(tern(x, n), h)))
def eps(A, h, n=5):
    S = set(A); return Fr(sum(1 for x in A if oplus(x, h, n) not in S), len(A))
h = [1, 0, 2, 0, 0]; k = [0, 0, 1, 0, 2]          # (1,-1,0) and (0,1,-1) on ternary positions 0, 2, 4
print('eight-point example %s: cap %s, eps_h = %s, eps_k = %s, sum = %s' % (A, cap, eps(A, h), eps(A, k), eps(A, h) + eps(A, k)))
# --- affine covariance identity: C a maximum cap of [0,27), p = 59, all affine maps
C = [0, 1, 4, 6, 10, 15, 17, 18, 22, 23, 25]; Nn = 27; p = 59; n = 3
qq = Fr(len(C), p)
w = cmath.exp(2j * math.pi / 3)
xis = list(itertools.product(range(3), repeat=3))
acc = {xi: 0.0 for xi in xis}; maps = 0; allcaps = True; sizes = collections.Counter()
Cs = set(C)
for a in range(1, p):
    for b in range(p):
        img = set((a * c + b) % p for c in C)
        Aset = sorted(v for v in img if v < Nn)
        sizes[len(Aset)] += 1
        if any((x + z) % 2 == 0 and (x + z) // 2 in img and (x + z) // 2 < Nn for x in Aset for z in Aset if x < z): allcaps = False
        for xi in xis:
            e = sum(((1 if v in img else 0) - float(qq)) * w ** (-(sum(s * d for s, d in zip(xi, tern(v, 3))) % 3)) for v in range(Nn)) / Nn
            acc[xi] += abs(e) ** 2
        maps += 1
sig2 = float(qq * (1 - qq) * p / (Nn * (p - 1))); e02 = float(qq * (1 - qq) * (p - Nn) / (Nn * (p - 1)))
dev = max(abs(acc[xi] / maps - (e02 if xi == (0, 0, 0) else sig2)) for xi in xis)
print('affine maps mod %d: %d maps, every image a cap: %s; mean |A| = %.4f (= N q = %.4f); max |E|e_xi|^2 - formula| = %.2e (sigma^2 = %.6f)' % (
    p, maps, allcaps, sum(s * c for s, c in sizes.items()) / maps, Nn * float(qq), dev, sig2))
