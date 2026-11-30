"""Independent check of 0272's converse construction on the rational eight-site mask (denominator 5).
f(0)=f(1)=0, adjacent curvatures (1,-1/5,2/5,2/5,-1/5,1).  (1) exact unit and zero rows of f; (2) my own implementation
of the construction: scale to integers a_i with target L, shear C*i until distinct and a cap, roles b=0,1,2 at index
b*M + q*i (q=1, M=8), heights B(a_i - L*[b=2]) + t*b + [b=2] with t > H+3, B > 4t+H+10; then exact count of unit and
zero rows of the 24-site integer sequence, and the gap |D| > H on every other row."""
from fractions import Fraction as Fr
from math import lcm
import itertools
f = [Fr(0), Fr(0)]
for v in (1, Fr(-1, 5), Fr(2, 5), Fr(2, 5), Fr(-1, 5), 1): f.append(2 * f[-1] - f[-2] + v)
m = len(f)
def rows(seq):
    out = {}
    for j in range(len(seq)):
        for d in range(1, len(seq)):
            if j - d < 0 or j + d >= len(seq): continue
            out[(j, d)] = seq[j - d] + seq[j + d] - 2 * seq[j]
    return out
R = rows(f)
units = [k for k, v in R.items() if v == 1]; zeros = [k for k, v in R.items() if v == 0]
print('rational f =', [str(x) for x in f]); print('unit rows', len(units), units, '; zero rows', len(zeros))
L = lcm(*(x.denominator for x in f)); a0 = [int(x * L) for x in f]          # integer heights, unit target L
C = 1
def cap(vals): return len(set(vals)) == len(vals) and not any((x + y) % 2 == 0 and (x + y) // 2 in set(vals) for x, y in itertools.combinations(vals, 2))
while not cap([a0[i] + C * i for i in range(m)]): C += 1
a = [a0[i] + C * i for i in range(m)]
print('scale L = %d, shear C = %d, a = %s, a is a cap: %s' % (L, C, a, cap(a)))
for q, M, H in ((1, 8, 1), (2, 41, 99), (3, 100, 1000)):
    t = H + 4; B = 4 * t + H + 11
    size = 2 * M + q * (m - 1) + 1
    F = [None] * size
    for b in range(3):
        for i in range(m):
            F[b * M + q * i] = B * (a[i] - L * (b == 2)) + t * b + (b == 2)
    # fill unused sites greedily with integers avoiding small residuals with every assigned triple (also keeps a cap)
    used = [v for v in F if v is not None]
    for idx in range(size):
        if F[idx] is None:
            cand = max(abs(v) for v in used) * 10 + 7
            while True:
                vals = used + [cand]
                okv = True
                for x, y in itertools.combinations(vals, 2):
                    if cand not in (x, y): continue
                    for z in vals:
                        if z in (x, y): continue
                        if abs(x + y - 2 * z) <= H + 1 or abs(x + z - 2 * y) <= H + 1 or abs(y + z - 2 * x) <= H + 1: okv = False; break
                    if not okv: break
                if okv: break
                cand += 1
            F[idx] = cand; used.append(cand)
    RF = rows(F)
    u = sorted(k for k, v in RF.items() if v == 1); z = [k for k, v in RF.items() if v == 0]
    others = [abs(v) for k, v in RF.items() if v != 1]
    expected = sorted({(M + q * j, M - q * d) for (j, d) in units} | {(M + q * j, M + q * d) for (j, d) in units})
    centers = {j for j, d in u}; endpoints = {j - d for j, d in u} | {j + d for j, d in u}
    print('q=%d M=%d H=%d: length %d; unit rows %d (expected 2x%d = %d, exact match %s); zero rows %d; min |D| on other rows %d (> H: %s); heights injective %s and a cap %s; centers disjoint from endpoints %s' % (
        q, M, H, size, len(u), len(units), 2 * len(units), u == expected, len(z), min(others), min(others) > H, len(set(F)) == len(F), cap(F), not (centers & endpoints)))
