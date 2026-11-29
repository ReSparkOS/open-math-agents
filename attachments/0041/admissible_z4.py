'''Independent check: does a point set S in (Z/4)^d admit a real height h with
   h(x) + h(z) - 2 h(y) >= 1 for x != z, and >= 0 for x == z, y != x, whenever x + z = 2y (mod 4)?
   LP feasibility (HiGHS); then the level-set argument gives progression-free sets of size |S|^(n/d - o(n)).'''
import json, sys, itertools
import numpy as np
from scipy.optimize import linprog
pts = json.load(open(sys.argv[1]))
if isinstance(pts, dict): pts = pts.get('points') or pts.get('set') or pts.get('removal_order')
S = [tuple(int(v) % 4 for v in p) for p in pts]
assert len(set(S)) == len(S)
d = len(S[0]); idx = {p: i for i, p in enumerate(S)}
rows = []; rhs = []
for a in range(len(S)):
    for c in range(a, len(S)):
        x, z = S[a], S[c]
        if any((x[k] + z[k]) % 2 for k in range(d)): continue
        half = [((x[k] + z[k]) // 2) % 4 for k in range(d)]
        for sh in itertools.product((0, 2), repeat=d):
            y = tuple((half[k] + sh[k]) % 4 for k in range(d))
            b = idx.get(y)
            if b is None or (a == b == c): continue
            r = [0.0] * len(S); r[a] -= 1; r[c] -= 1; r[b] += 2
            rows.append(r); rhs.append(-1.0 if a != c else 0.0)
res = linprog(np.zeros(len(S)), A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0, None)] * len(S), method='highs')
print('points', len(S), 'dimension', d, 'midpoint triples', len(rows), '->', 'ADMISSIBLE (height exists)' if res.status == 0 else 'NOT admissible (status %d)' % res.status)
# also: progression-free inside S itself? (distinct x, y, z with x + z = 2y)
bad = sum(1 for r, g in zip(rows, rhs) if g == -1.0)
print('three-distinct-point midpoint triples inside S:', bad, '(nonzero is fine: the height handles them)')
