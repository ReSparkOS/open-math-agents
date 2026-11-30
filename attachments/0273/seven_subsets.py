"""0267 eight-row example: for every 7-equation subset, does its row span avoid EVERY coincidence and EVERY proper
progression form inside each role?  If so, a generic point of its solution space realizes the seven equations with
three progression-free roles (distinct sites, no 3-AP), i.e. the seven 'coexist in progression-free sets'.  Also
exhibit an explicit integer realization for each subset and recheck it directly."""
import itertools, random
from fractions import Fraction as Fr
eqs = [(0, 2, 2), (0, 4, 4), (2, 0, 2), (3, 2, 5), (4, 0, 4), (4, 6, 3), (6, 4, 3), (6, 6, 5)]
xs = sorted({e[0] for e in eqs}); ys = sorted({e[1] for e in eqs}); zs = sorted({e[2] for e in eqs})
var = {('x', a): i for i, a in enumerate(xs)}; var.update({('y', a): len(xs) + i for i, a in enumerate(ys)}); var.update({('z', a): len(xs) + len(ys) + i for i, a in enumerate(zs)})
V = len(var)
def row(e):
    r = [0] * V; r[var['x', e[0]]] += 1; r[var['y', e[1]]] += 1; r[var['z', e[2]]] -= 1; return r
def rref(rows):
    M = [list(map(Fr, r)) for r in rows]; piv = []; k = 0
    for c in range(V):
        p = next((i for i in range(k, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[k], M[p] = M[p], M[k]; M[k] = [a / M[k][c] for a in M[k]]
        for i in range(len(M)):
            if i != k and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[k])]
        piv.append(c); k += 1
    return M[:k], piv
forms = []
for role, lst in (('x', xs), ('y', ys), ('z', zs)):
    for p, q in itertools.combinations(lst, 2):
        f = [0] * V; f[var[role, p]] = 1; f[var[role, q]] = -1; forms.append(f)
    for p, q, r in itertools.permutations(lst, 3):
        if p < r:
            f = [0] * V; f[var[role, p]] += 1; f[var[role, r]] += 1; f[var[role, q]] -= 2; forms.append(f)
rng = random.Random(1)
for drop in range(8):
    sub = [e for k, e in enumerate(eqs) if k != drop]
    R, piv = rref([row(e) for e in sub]); r0 = len(R)
    bad = sum(1 for f in forms if len(rref([row(e) for e in sub] + [f])[0]) == r0)
    # explicit realization: random integer values for free variables, solve pivots, recheck
    free = [c for c in range(V) if c not in piv]
    for _ in range(200):
        val = {c: Fr(rng.randrange(-50, 51)) for c in free}
        for i, pc in enumerate(piv): val[pc] = -sum(R[i][c] * val[c] for c in free)
        vals = [val[c] for c in range(V)]
        ok = all(vals[var['x', e[0]]] + vals[var['y', e[1]]] == vals[var['z', e[2]]] for e in sub)
        roles = [[vals[var[ro, a]] for a in lst] for ro, lst in (('x', xs), ('y', ys), ('z', zs))]
        distinct = all(len(set(r)) == len(r) for r in roles)
        capfree = all(not (a + c == 2 * b) for r in roles for a, b, c in itertools.permutations(r, 3) if a != c)
        if ok and distinct and capfree: break
    print('drop equation %d %s: forms in span %d ; explicit progression-free realization found %s' % (drop, eqs[drop], bad, ok and distinct and capfree))
