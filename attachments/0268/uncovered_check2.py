"""The 434 row/column-monotone 14-cell n=5 tables that contain neither 4-cell shape: decide each exactly over Q
(forced coincidence / forced progression by exact rank; strict-order feasibility by Fourier-Motzkin on the nullspace),
and record the minimal certificate (smallest subset of rows spanning a coincidence or progression form) or 'order'."""
import json, itertools, collections, sys
from fractions import Fraction as Fr
sys.setrecursionlimit(10000)
n = 5; V = 15
X = lambda i: i; Y = lambda j: n + j; Zc = lambda k: 2 * n + k
T = [ [tuple(c) for c in t] for t in json.load(open('uncovered_5_14.json'))]
def rank(rows):
    M = [list(map(Fr, r)) for r in rows]; r = 0
    for c in range(V):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
targets = []
for rn, role in (('X', X), ('Y', Y), ('Z', Zc)):
    for a, b in itertools.combinations(range(n), 2):
        f = [0] * V; f[role(a)] = 1; f[role(b)] = -1; targets.append((('coin', rn, (a, b)), f))
    for a, b, c in itertools.combinations(range(n), 3):
        f = [0] * V; f[role(a)] += 1; f[role(c)] += 1; f[role(b)] -= 2; targets.append((('prog', rn, (a, b, c)), f))
def eqrow(c):
    i, j, k = c; e = [0] * V; e[X(i)] += 1; e[Y(j)] += 1; e[Zc(k)] -= 1; return e
def nullspace(rows):
    M = [list(map(Fr, r)) for r in rows]; piv = []; r = 0
    for c in range(V):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; M[r] = [a / M[r][c] for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    B = []
    for fcol in [c for c in range(V) if c not in piv]:
        v = [Fr(0)] * V; v[fcol] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -M[i][fcol]
        B.append(v)
    return B
orders = []
for role in (X, Y, Zc):
    for i in range(n - 1):
        g = [0] * V; g[role(i + 1)] = 1; g[role(i)] = -1; orders.append(g)
def strictly_feasible(M):
    rows = [list(r) for r in M]
    for d in range((len(rows[0]) if rows else 0) - 1, -1, -1):
        P = [r for r in rows if r[d] > 0]; Nn = [r for r in rows if r[d] < 0]; Zr = [r for r in rows if r[d] == 0]
        new = [r[:d] for r in Zr] + [[(-q[d]) * a + p[d] * b for a, b in zip(p[:d], q[:d])] for p in P for q in Nn]
        seen = set(); rows = []
        for r in new:
            g = next((abs(x) for x in r if x != 0), None)
            key = tuple(x / g for x in r) if g else tuple(r)
            if key not in seen: seen.add(key); rows.append(r)
        if any(all(x == 0 for x in r) for r in rows): return False
    return not rows
def shape(sub, name):
    kind, role, idx = name
    rows = sorted({c[0] for c in sub} | (set(idx) if role == 'X' else set())); cols = sorted({c[1] for c in sub} | (set(idx) if role == 'Y' else set()))
    labs = sorted({c[2] for c in sub} | (set(idx) if role == 'Z' else set()))
    R = {v: i for i, v in enumerate(rows)}; C = {v: i for i, v in enumerate(cols)}; Lb = {v: i for i, v in enumerate(labs)}
    mp = {'X': R, 'Y': C, 'Z': Lb}[role]
    sh = (kind, role, tuple(mp[v] for v in idx), tuple(sorted((R[a], C[b], Lb[c]) for a, b, c in sub)))
    t_role = {'X': 'Y', 'Y': 'X', 'Z': 'Z'}[role]
    t = (kind, t_role, sh[2], tuple(sorted((b, a, c) for a, b, c in sh[3])))
    return min(sh, t)
P = (1 << 61) - 1
def rank_mod(rows):
    M = [[a % P for a in r] for r in rows]; r = 0
    for c in range(V):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = pow(M[r][c], P - 2, P); M[r] = [(a * inv) % P for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        r += 1
    return r
rank_exact = rank
verdict = collections.Counter(); sizes = collections.Counter(); shapes = collections.Counter(); realizable = []
forced_tables = []
for cells in T:
    rows = [eqrow(c) for c in cells]; r0 = rank(rows)
    hit = [name for name, f in targets if rank(rows + [f]) == r0]
    if not hit:
        B = nullspace(rows)
        M = [[sum(g[k] * b[k] for k in range(V)) for b in B] for g in orders]
        if B and strictly_feasible(M): verdict['REALIZABLE'] += 1; realizable.append(cells); continue
        verdict['order only'] += 1; continue
    verdict['forced ' + hit[0][0]] += 1; forced_tables.append(cells)
print('434 uncovered tables: verdicts %s ; realizable %s' % (dict(verdict), realizable[:2]), flush=True)
rank = rank_mod
for cells in forced_tables:
    found = None
    for s in range(2, 8):
        res = []
        for sub in itertools.combinations(cells, s):
            rr = [eqrow(c) for c in sub]; rk = rank(rr)
            if rk < s: continue
            for name, f in targets:
                if rank(rr + [f]) == rk: res.append(shape(sub, name))
        if res: found = (s, sorted(set(res))); break
    if found is None: sizes['>7'] += 1; continue
    sizes[found[0]] += 1
    for x in found[1]: shapes[x] += 1
print('minimal certificate sizes: %s; distinct minimal shapes: %d' % (dict(sorted(sizes.items(), key=lambda kv: str(kv[0]))), len(shapes)))
for x, c in shapes.most_common(12): print('   in %3d tables: %s' % (c, x))
print('realizable:', realizable[:3])
