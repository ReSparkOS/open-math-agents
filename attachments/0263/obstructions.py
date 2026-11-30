"""Minimal linear certificates for over-full monotone tables.  For a table (cells (i,j,k): x_i + y_j = z_k) and the
targets e_a - e_b (coincidence) and progression forms (inside one role), find the smallest subsets of cells whose
equations span a target (exact rank over Q).  Normalize each minimal certificate to a shape: compress used rows,
columns, labels to consecutive indices; record target type.  Mode A (n=4): all monotone 11-cell tables.
Mode B (n=5): a uniform random sample of monotone 14-cell tables (exact DP counts for sampling)."""
import itertools, random, sys, collections
from fractions import Fraction as Fr
from functools import lru_cache
def setup(n):
    V = 3 * n
    X = lambda i: i; Y = lambda j: n + j; Zc = lambda k: 2 * n + k
    targets = []
    for rn, role in (('X', X), ('Y', Y), ('Z', Zc)):
        for a, b in itertools.combinations(range(n), 2):
            f = [0] * V; f[role(a)] = 1; f[role(b)] = -1; targets.append((('coin', rn, (a, b)), f))
        for a, b, c in itertools.combinations(range(n), 3):
            f = [0] * V; f[role(a)] += 1; f[role(c)] += 1; f[role(b)] -= 2; targets.append((('prog', rn, (a, b, c)), f))
    return V, X, Y, Zc, targets
def rank(rows, V):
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
def shape(cells, tgt):
    rows = sorted({c[0] for c in cells}); cols = sorted({c[1] for c in cells}); labs = sorted({c[2] for c in cells})
    kind, role, idx = tgt
    # include target indices in the compression of their role
    if role == 'X': rows = sorted(set(rows) | set(idx))
    if role == 'Y': cols = sorted(set(cols) | set(idx))
    if role == 'Z': labs = sorted(set(labs) | set(idx))
    R = {v: i for i, v in enumerate(rows)}; C = {v: i for i, v in enumerate(cols)}; Lb = {v: i for i, v in enumerate(labs)}
    cs = tuple(sorted((R[a], C[b], Lb[c]) for a, b, c in cells))
    mp = {'X': R, 'Y': C, 'Z': Lb}[role]
    return (kind, role, tuple(mp[v] for v in idx), cs)
def canon(sh):            # identify X<->Y transposition
    kind, role, idx, cs = sh
    t_role = {'X': 'Y', 'Y': 'X', 'Z': 'Z'}[role]
    t = (kind, t_role, idx, tuple(sorted((b, a, c) for a, b, c in cs)))
    return min(sh, t)
def minimal_certs(cells, n, maxsize=7):
    V, X, Y, Zc, targets = setup(n)
    eq = {c: [0] * V for c in cells}
    for c in cells:
        i, j, k = c; e = eq[c]; e[X(i)] += 1; e[Y(j)] += 1; e[Zc(k)] -= 1
    for s in range(2, maxsize + 1):
        found = []
        for sub in itertools.combinations(cells, s):
            rows = [eq[c] for c in sub]; r0 = rank(rows, V)
            if r0 < s: continue                      # dependent subset cannot be minimal
            for name, f in targets:
                if rank(rows + [f], V) == r0: found.append(shape(sub, name))
        if found: return s, sorted({canon(x) for x in found})
    return None, []
def tables(n, target):
    row_opts = [tuple(zip(cols, labs)) for t in range(n + 1) for cols in itertools.combinations(range(n), t) for labs in itertools.combinations(range(n), t)]
    @lru_cache(None)
    def cnt(i, colmax, have):
        if i == n: return 1 if have == target else 0
        tot = 0
        for opt in row_opts:
            if have + len(opt) > target or have + len(opt) + n * (n - 1 - i) < target: continue
            if any(lab <= colmax[c] for c, lab in opt): continue
            nm = list(colmax)
            for c, lab in opt: nm[c] = lab
            tot += cnt(i + 1, tuple(nm), have + len(opt))
        return tot
    def sample(rng):
        i, colmax, have, cells = 0, tuple([-1] * n), 0, []
        while i < n:
            opts = []
            for opt in row_opts:
                if have + len(opt) > target or have + len(opt) + n * (n - 1 - i) < target: continue
                if any(lab <= colmax[c] for c, lab in opt): continue
                nm = list(colmax)
                for c, lab in opt: nm[c] = lab
                w = cnt(i + 1, tuple(nm), have + len(opt))
                if w: opts.append((w, opt, tuple(nm)))
            r = rng.randrange(sum(w for w, _, _ in opts))
            for w, opt, nm in opts:
                if r < w: break
                r -= w
            cells += [(i, c, lab) for c, lab in opt]; have += len(opt); colmax = nm; i += 1
        return cells
    def allt():
        out = []
        def rec(i, colmax, have, cells):
            if i == n:
                if have == target: out.append(cells)
                return
            for opt in row_opts:
                if have + len(opt) > target or have + len(opt) + n * (n - 1 - i) < target: continue
                if any(lab <= colmax[c] for c, lab in opt): continue
                nm = list(colmax)
                for c, lab in opt: nm[c] = lab
                rec(i + 1, tuple(nm), have + len(opt), cells + [(i, c, lab) for c, lab in opt])
        rec(0, tuple([-1] * n), 0, []); return out
    return cnt(0, tuple([-1] * n), 0), sample, allt
mode = sys.argv[1]
if mode == 'A':
    total, _, allt = tables(4, 11)
    T = allt(); sizes = collections.Counter(); shapes = collections.Counter(); per_table = []
    for cells in T:
        s, sh = minimal_certs(cells, 4)
        sizes[s] += 1; per_table.append(sh)
        for x in sh: shapes[x] += 1
    print('n=4: %d monotone 11-cell tables; minimal certificate size distribution %s; %d distinct minimal shapes' % (len(T), dict(sorted(sizes.items())), len(shapes)))
    for x, c in shapes.most_common(): print('   in %2d tables: %s' % (c, x))
    # greedy cover: smallest family of shapes such that every table contains at least one
    uncovered = set(range(len(T))); fam = []
    while uncovered:
        best = max(shapes, key=lambda x: sum(1 for t in uncovered if x in per_table[t]))
        fam.append(best); uncovered -= {t for t in uncovered if best in per_table[t]}
    print('greedy covering family of minimal shapes (size %d): %s' % (len(fam), fam))
else:
    k = int(sys.argv[2]); total, sample, _ = tables(5, 14); rng = random.Random(5)
    sizes = collections.Counter(); shapes = collections.Counter()
    for _ in range(k):
        cells = sample(rng); s, sh = minimal_certs(cells, 5, maxsize=6)
        sizes[s] += 1
        for x in sh: shapes[x] += 1
    print('n=5: %d monotone 14-cell tables; sample of %d: minimal certificate sizes %s; %d distinct shapes' % (total, k, dict(sorted(sizes.items(), key=lambda kv: (kv[0] is None, kv[0] or 0))), len(shapes)))
    for x, c in shapes.most_common(25): print('   in %4d sampled tables: %s' % (c, x))
