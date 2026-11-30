"""Combinatorial certificate: does every row/column-monotone n x n table with exactly t labelled cells contain one of
the two 4-cell obstruction shapes?  Each shape forces a proper progression in one role, so full coverage proves
T(n) <= t - 1 with no linear algebra:
  Z-rectangle  rows i<i', cols j<j':  L(i,j'), L(i',j) labelled and equal, L(i,j), L(i',j') labelled
               -> z_{L(i,j)} + z_{L(i',j')} = 2 z_{L(i,j')}   (three distinct labels by monotonicity)
  X-staircase  rows i<i'<i'', cols j<j':  L(i,j') = L(i',j) and L(i',j') = L(i'',j)  -> x_i' - x_i = y_j' - y_j = x_i'' - x_i'
  Y-staircase  transpose: cols j<j'<j'', rows i<i':  L(i',j) = L(i,j') and L(i',j') = L(i,j'')
DFS over rows; a partial table containing a shape is credited with all its completions (exact DP count)."""
import itertools, sys
from functools import lru_cache
n, t = int(sys.argv[1]), int(sys.argv[2])
opts = [tuple(zip(c, l)) for s in range(n + 1) for c in itertools.combinations(range(n), s) for l in itertools.combinations(range(n), s)]
@lru_cache(None)
def cnt(i, colmax, have):
    if i == n: return 1 if have == t else 0
    tot = 0
    for o in opts:
        if have + len(o) > t or have + len(o) + n * (n - 1 - i) < t: continue
        if any(l <= colmax[c] for c, l in o): continue
        nm = list(colmax)
        for c, l in o: nm[c] = l
        tot += cnt(i + 1, tuple(nm), have + len(o))
    return tot
def has_shape(L, r):          # L: dict (row, col) -> label for rows <= r; check shapes whose last row is r
    cols = range(n)
    for i in range(r):        # Z-rectangle and Y-staircase use rows i < r
        for j, jj in itertools.combinations(cols, 2):
            a, b, c, d = L.get((i, j)), L.get((i, jj)), L.get((r, j)), L.get((r, jj))
            if a is not None and b is not None and c is not None and d is not None and b == c: return 'Zrect'
        for j, jj, jjj in itertools.combinations(cols, 3):
            if L.get((r, j)) is not None and L.get((r, j)) == L.get((i, jj)) and L.get((r, jj)) is not None and L.get((r, jj)) == L.get((i, jjj)): return 'Ystair'
    for i, ii in itertools.combinations(range(r), 2):
        for j, jj in itertools.combinations(cols, 2):
            if L.get((i, jj)) is not None and L.get((i, jj)) == L.get((ii, j)) and L.get((ii, jj)) is not None and L.get((ii, jj)) == L.get((r, j)): return 'Xstair'
    return None
covered = {'Zrect': 0, 'Ystair': 0, 'Xstair': 0}; uncovered = []
def dfs(i, colmax, have, L):
    if i == n:
        if have == t: uncovered.append(sorted((r, c, l) for (r, c), l in L.items()))
        return
    for o in opts:
        if have + len(o) > t or have + len(o) + n * (n - 1 - i) < t: continue
        if any(l <= colmax[c] for c, l in o): continue
        nm = list(colmax)
        for c, l in o: nm[c] = l
        L2 = dict(L); L2.update({(i, c): l for c, l in o})
        s = has_shape(L2, i)
        if s:
            covered[s] += cnt(i + 1, tuple(nm), have + len(o)); continue
        dfs(i + 1, tuple(nm), have + len(o), L2)
total = cnt(0, tuple([-1] * n), 0)
dfs(0, tuple([-1] * n), 0, {})
print('n=%d t=%d: %d monotone tables; covered by a shape (first found): %s = %d; uncovered %d' % (n, t, total, covered, sum(covered.values()), len(uncovered)))
import json
json.dump(uncovered, open('uncovered_%d_%d.json' % (n, t), 'w'))
for u in uncovered[:8]: print('   uncovered:', u)
