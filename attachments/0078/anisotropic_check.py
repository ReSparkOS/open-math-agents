"""Exact check of the strengthened planar inequality in 0077 (Anisotropic-integer-lower-bound.md, section 1):
on every modular midpoint row (x, y, z) of the published tile T_eps (repeated endpoints included),
    Dh >= d1^2 + d2^2 + 6 eps^-2 (d1 + d2)^2,   h = 24 eps^-2 s^2 + 6 g(x1),  s = x1 + x2,  g(u) = (u mod 1/2)^2,
d = x - z in ordinary representatives.  Exact rationals on q-grids with a generic phase; also checks Lemma 4.4 as used
(s(y) <= (s(x) + s(z))/2) and the height bound 0 <= h <= 100 eps^-2.  usage: anisotropic_check.py eps q [q ...]"""
import sys, itertools
from fractions import Fraction as Q
exec(open('analyze_witness.py').read().split("W = json.load")[0])
eps = Q(sys.argv[1]); REG = source_regions(eps=eps)
g = lambda u: (u - (u // Q(1, 2)) * Q(1, 2)) ** 2
for q in map(int, sys.argv[2:]):
    ph = (Q(1, 7), Q(2, 11))
    pts = [(i, j) for i in range(q) for j in range(q) if any(inside(R, ((i + ph[0]) / q, (j + ph[1]) / q)) for R in REG)]
    S = set(pts); X = {p: ((p[0] + ph[0]) / q, (p[1] + ph[1]) / q) for p in pts}
    h = {p: 24 / eps ** 2 * (X[p][0] + X[p][1]) ** 2 + 6 * g(X[p][0]) for p in pts}
    rows = bad = lemma_bad = 0; min_slack = None; half = q // 2
    for a, c in itertools.combinations_with_replacement(pts, 2):
        if (a[0] + c[0]) % 2 or (a[1] + c[1]) % 2: continue
        b0 = ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2)
        for sh in itertools.product((0, half), repeat=2):
            b = ((b0[0] + sh[0]) % q, (b0[1] + sh[1]) % q)
            if b not in S or (a == c and b == a) or (a != c and (b == a or b == c)): continue
            rows += 1
            d1 = X[a][0] - X[c][0]; d2 = X[a][1] - X[c][1]
            Dh = h[a] + h[c] - 2 * h[b]
            need = d1 * d1 + d2 * d2 + 6 / eps ** 2 * (d1 + d2) ** 2
            slack = Dh - need
            if slack < 0: bad += 1
            if min_slack is None or slack < min_slack: min_slack = slack
            if sum(X[b]) > (sum(X[a]) + sum(X[c])) / 2: lemma_bad += 1
    hmax = max(h.values())
    print('eps=%s q=%d: %d tile points, %d rows (repeated endpoints included); violations of the strengthened inequality: %d; '
          'min slack %.6f; rows with s(y) > (s(x)+s(z))/2: %d; max h = %.2f <= 100/eps^2 = %s'
          % (eps, q, len(pts), rows, bad, float(min_slack), lemma_bad, float(hmax), 100 / eps ** 2)); sys.stdout.flush()
