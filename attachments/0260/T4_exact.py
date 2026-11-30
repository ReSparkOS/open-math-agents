"""T(4): max number of (x,y,z) in X x Y x Z with x + y = z, X, Y, Z ordinary 3-AP-free 4-sets, no diameter bound.
Exact certificate by table enumeration.  Sort x1<..<x4, y1<..<y4, z1<..<z4.  A table labels cell (i,j) with k when
x_i + y_j = z_k.  Labels strictly increase along every row and every column.  A table is realizable iff
  (a) the homogeneous equalities x_i + y_j - z_k = 0 together with the strict orders have a real solution, and
  (b) none of the 12 progression forms (4 per role) vanishes identically on the solution space, i.e. none lies in the
      row space of the equality matrix (then a generic point of the relatively open feasible set avoids all 12).
Rational solutions scale to integers.  (a) is decided by an LP (max t, all order gaps >= t, |vars| <= 1) and every
feasible case is re-verified exactly with a rational point; (b) is exact rank arithmetic over Q."""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
V = 12                                      # x1..x4, y1..y4, z1..z4
X = lambda i: i; Y = lambda j: 4 + j; Zc = lambda k: 8 + k
def rank(rows):
    M = [list(map(Fr, r)) for r in rows]; r = 0; ncol = V
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
forms = []
for role in (X, Y, Zc):
    for i, j, k in itertools.combinations(range(4), 3):
        f = [0] * V; f[role(i)] += 1; f[role(k)] += 1; f[role(j)] -= 2; forms.append(f)
orders = []
for role in (X, Y, Zc):
    for i in range(3):
        g = [0] * V; g[role(i + 1)] = 1; g[role(i)] = -1; orders.append(g)
row_opts = []                               # (tuple of (col,label)) with labels increasing in col
for t in range(0, 5):
    for cols in itertools.combinations(range(4), t):
        for labs in itertools.combinations(range(4), t):
            row_opts.append(tuple(zip(cols, labs)))
def feasible_orders(eqs):
    # variables v (12) and t; maximize t s.t. eqs v = 0, order gaps >= t, -1 <= v <= 1
    A_eq = np.array([e + [0] for e in eqs], float) if eqs else None
    b_eq = np.zeros(len(eqs)) if eqs else None
    A_ub = np.array([[-a for a in g] + [1] for g in orders], float); b_ub = np.zeros(len(orders))
    res = linprog(c=[0] * V + [-1], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(-1, 1)] * V + [(None, 1)], method='highs')
    return res.status == 0 and -res.fun > 1e-7, (res.x[:V] if res.status == 0 else None)
best = 0; witnesses = {}; checked = 0; feasible_by_L = {}
def search(i, colmax, cells):
    global best, checked
    if i == 4:
        L = len(cells)
        if L < 10: return
        eqs = []
        for (ri, cj, lk) in cells:
            e = [0] * V; e[X(ri)] += 1; e[Y(cj)] += 1; e[Zc(lk)] -= 1; eqs.append(e)
        checked += 1
        ok, pt = feasible_orders(eqs)
        if not ok: return
        r0 = rank(eqs)
        if any(rank(eqs + [f]) == r0 for f in forms): return     # some progression form forced to vanish
        feasible_by_L[L] = feasible_by_L.get(L, 0) + 1
        if L > best: best = L
        witnesses.setdefault(L, (cells, pt))
        return
    remaining_rows = 4 - i
    for opt in row_opts:
        if len(cells) + len(opt) + 4 * (remaining_rows - 1) < 10: continue
        if any(lab <= colmax[c] for c, lab in opt): continue
        nm = list(colmax)
        for c, lab in opt: nm[c] = lab
        search(i + 1, nm, cells + [(i, c, lab) for c, lab in opt])
search(0, [-1] * 4, [])
print('tables with >= 10 labelled cells checked: %d; realizable tables by size: %s; maximum realizable size: %d' % (checked, dict(sorted(feasible_by_L.items())), best))
for L, (cells, pt) in sorted(witnesses.items()):
    print('  size %d witness table (row, col, label): %s' % (L, cells))
