"""Exact (all-rational) certificate for T(4) <= 10, independent of floating point.
For every monotone table with >= 10 labelled cells: nullspace basis P of the equality matrix (exact), then strict
feasibility of the 9 order gaps on that space by Fourier-Motzkin elimination over Q (homogeneous strict system:
feasible iff elimination ends with no rows), then the 12 progression forms by exact rank.  Each realizable table
gets an explicit integer point, re-checked directly (3-AP-free roles, exact count of x + y = z)."""
import itertools
from fractions import Fraction as Fr
V = 12
def rref(rows):
    M = [list(map(Fr, r)) for r in rows]; piv = []; r = 0
    for c in range(V):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [a / M[r][c] for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    return M[:r], piv
def nullspace(rows):
    R, piv = rref(rows); free = [c for c in range(V) if c not in piv]; basis = []
    for f in free:
        v = [Fr(0)] * V; v[f] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -R[i][f]
        basis.append(v)
    return basis
def strictly_feasible(M):                    # exists w with M w > 0 (homogeneous, strict), exact Fourier-Motzkin
    rows = [list(r) for r in M]
    nvar = len(rows[0]) if rows else 0
    for d in range(nvar - 1, -1, -1):
        P = [r for r in rows if r[d] > 0]; Nn = [r for r in rows if r[d] < 0]; Z = [r for r in rows if r[d] == 0]
        new = [r[:d] for r in Z]
        for p in P:
            for n in Nn:
                new.append([(-n[d]) * a + p[d] * b for a, b in zip(p[:d], n[:d])])
        # drop duplicate / positive-multiple rows to limit growth
        seen = set(); rows = []
        for r in new:
            g = next((abs(x) for x in r if x != 0), None)
            key = tuple(x / g for x in r) if g else tuple(r)
            if key not in seen: seen.add(key); rows.append(r)
        if any(all(x == 0 for x in r) for r in rows): return False      # 0 > 0
    return len(rows) == 0 or all(False for r in rows)
X = lambda i: i; Y = lambda j: 4 + j; Zc = lambda k: 8 + k
roles = (X, Y, Zc)
orders = []
for role in roles:
    for i in range(3):
        g = [0] * V; g[role(i + 1)] = 1; g[role(i)] = -1; orders.append(g)
forms = []
for role in roles:
    for i, j, k in itertools.combinations(range(4), 3):
        f = [0] * V; f[role(i)] += 1; f[role(k)] += 1; f[role(j)] -= 2; forms.append(f)
row_opts = [tuple(zip(cols, labs)) for t in range(5) for cols in itertools.combinations(range(4), t) for labs in itertools.combinations(range(4), t)]
tables = []
def gen(i, colmax, cells):
    if i == 4:
        if len(cells) >= 10: tables.append(cells)
        return
    for opt in row_opts:
        if len(cells) + len(opt) + 4 * (3 - i) < 10: continue
        if any(lab <= colmax[c] for c, lab in opt): continue
        nm = list(colmax)
        for c, lab in opt: nm[c] = lab
        gen(i + 1, nm, cells + [(i, c, lab) for c, lab in opt])
gen(0, [-1] * 4, [])
def dot(a, b): return sum(x * y for x, y in zip(a, b))
real = {}
for cells in tables:
    eqs = []
    for (ri, cj, lk) in cells:
        e = [0] * V; e[X(ri)] += 1; e[Y(cj)] += 1; e[Zc(lk)] -= 1; eqs.append(e)
    B = nullspace(eqs)
    if not B: continue
    M = [[dot(g, b) for b in B] for g in orders]
    if not strictly_feasible(M): continue
    R0, _ = rref(eqs); r0 = len(R0)
    if any(len(rref(eqs + [f])[0]) == r0 for f in forms): continue
    real.setdefault(len(cells), []).append((cells, B))
print('monotone tables with >= 10 cells: %d; exactly realizable by size: %s' % (len(tables), {k: len(v) for k, v in sorted(real.items())}))
# explicit integer witnesses: search small integer combinations of the basis for a point with strict orders and no 3-AP
for L, lst in sorted(real.items()):
    for cells, B in lst:
        found = None
        for coeffs in itertools.product(range(-6, 7), repeat=len(B)):
            v = [sum(c * b[k] for c, b in zip(coeffs, B)) for k in range(V)]
            xs, ys, zs = v[0:4], v[4:8], v[8:12]
            if not all(a < b for s in (xs, ys, zs) for a, b in zip(s, s[1:])): continue
            if any(s[i] + s[k] == 2 * s[j] for s in (xs, ys, zs) for i, j, k in itertools.combinations(range(4), 3)): continue
            den = 1
            for q in v: den = den * q.denominator // __import__('math').gcd(den, q.denominator)
            iv = [int(q * den) for q in v]; m0 = min(iv[0:4]); m1 = min(iv[4:8])
            Xs = [a - m0 for a in iv[0:4]]; Ys = [a - m1 for a in iv[4:8]]; Zs = [a - m0 - m1 for a in iv[8:12]]
            cnt = sum(1 for a in Xs for b in Ys if a + b in Zs)
            found = (Xs, Ys, Zs, cnt); break
        print('  size %d table %s -> integer witness X=%s Y=%s Z=%s, direct count %d' % ((L, cells) + found if found else (L, cells, None, None, None, None)))
