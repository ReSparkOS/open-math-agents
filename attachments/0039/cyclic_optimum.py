"""Largest admissible subset of the cyclic group Z/m, unrestricted (any subset, any real height).

S is admissible if some h: S -> R satisfies, for all x, y, z in S with x + z = 2y (mod m), not x = y = z:
    h(x) + h(z) - 2 h(y) >= 1  if x != z,      h(x) + h(z) - 2 h(y) >= 0  if x == z.
Admissibility is inherited by subsets, and {0, ..., floor(m/2)} is admissible (h = x^2 folded at the half period),
so the maximum is floor(m/2) + 1 as soon as no subset of size floor(m/2) + 2 is admissible. The script tests every
such subset up to rotation and reflection with an LP (HiGHS); every LP answer is a feasibility question only.
"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog

def rows(S, m):
    idx = {p: i for i, p in enumerate(S)}; out = []
    for a in range(len(S)):
        for c in range(a, len(S)):
            s = S[a] + S[c]
            for y in ([s // 2 % m, (s // 2 + m // 2) % m] if (s % 2 == 0 and m % 2 == 0) else
                      [s // 2 % m] if s % 2 == 0 else
                      ([((s + m) // 2) % m] if m % 2 == 1 else [])):
                b = idx.get(y)
                if b is None or (a == b == c): continue
                r = [0] * len(S); r[a] += 1; r[c] += 1; r[b] -= 2
                out.append((r, 1 if a != c else 0))
    return out

def admissible(S, m):
    R = rows(S, m)
    if not R: return True
    A = -np.array([r for r, _ in R], dtype=float); b = -np.array([g for _, g in R], dtype=float)
    res = linprog(np.zeros(len(S)), A_ub=A, b_ub=b, bounds=[(0, None)] * len(S), method='highs')
    return res.status == 0

def canonical(S, m):
    best = None
    for T in (S, tuple(sorted((-x) % m for x in S))):
        for t in T:
            c = tuple(sorted((x - t) % m for x in T))
            if best is None or c < best: best = c
    return best

for m in range(int(sys.argv[2]) if len(sys.argv) > 2 else 4, int(sys.argv[1]) + 1):
    k = m // 2 + 2; seen = set(); good = 0; tested = 0
    assert admissible(tuple(range(m // 2 + 1)), m)
    for rest in itertools.combinations(range(1, m), k - 1):
        S = (0,) + rest
        c = canonical(S, m)
        if c in seen: continue
        seen.add(c); tested += 1
        if admissible(c, m): good += 1; print('   ADMISSIBLE set of size', k, 'in Z/%d:' % m, c)
    print('Z/%-3d subsets of size %2d tested up to symmetry: %7d   admissible: %d   => maximum is %s' % (m, k, tested, good, (m // 2 + 1) if good == 0 else '>= %d' % k)); sys.stdout.flush()
