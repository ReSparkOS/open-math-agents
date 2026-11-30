"""Audit of 0262.  (1) For each of the six realizable 10-cell T(4) tables: exact general solution with x0 = y0 = 0;
express X and Y in terms of free parameters and check the parallelogram structure that the sphere argument needs
(X = (0,a,b,a+b) up to the X<->Y swap, Y one of (0,a,b-a,b), (0,b-a,a,b), (0,b-a,b,2b-a)), then the orthogonality
contradiction symbolically.  (2) The five-site binary-cube witness: vector sums in base 3 without carry, 13 rows,
all three sets progression-free and on the sphere about (1/2,1/2,1/2)."""
import itertools
from fractions import Fraction as Fr
import sympy as sp
tables = [
 [(0,1,0),(0,3,1),(1,0,0),(1,2,1),(1,3,2),(2,0,1),(2,1,2),(2,3,3),(3,0,2),(3,2,3)],
 [(0,2,0),(0,3,1),(1,0,0),(1,1,1),(1,3,2),(2,0,1),(2,2,2),(2,3,3),(3,0,2),(3,1,3)],
 [(0,2,0),(0,3,1),(1,1,0),(1,2,2),(1,3,3),(2,0,0),(2,1,1),(2,2,3),(3,0,2),(3,1,3)],
 [(0,2,0),(0,3,2),(1,1,0),(1,2,1),(1,3,3),(2,0,0),(2,1,2),(2,2,3),(3,0,1),(3,1,3)],
 [(0,1,0),(0,2,1),(0,3,2),(1,0,0),(1,2,2),(2,1,1),(2,3,3),(3,0,1),(3,1,2),(3,2,3)],
 [(0,1,0),(0,2,1),(0,3,2),(1,1,1),(1,3,3),(2,0,0),(2,2,2),(3,0,1),(3,1,2),(3,2,3)]]
x = sp.symbols('x0:4'); y = sp.symbols('y0:4'); z = sp.symbols('z0:4')
def para(S):   # is S (4 symbolic points with S[0]=0) a parallelogram 0,u,v,u+v (some labelling)? return (u, v)
    for i, j, k in itertools.permutations(range(1, 4), 3):
        if sp.simplify(S[i] + S[j] - S[k]) == 0: return (S[i], S[j])
    return None
for t, cells in enumerate(tables):
    eqs = [sp.Eq(x[i] + y[j], z[k]) for i, j, k in cells] + [sp.Eq(x[0], 0), sp.Eq(y[0], 0)]
    sol = sp.solve(eqs, list(x) + list(y) + list(z), dict=True)[0]
    X = [sp.simplify(sol.get(v, v)) for v in x]; Y = [sp.simplify(sol.get(v, v)) for v in y]
    free = sorted(set().union(*[e.free_symbols for e in X + Y]), key=str)
    pX, pY = para(X), para(Y)
    # orthogonality from each parallelogram on a sphere: <u,v> = 0 with symbolic vectors -> use Gram parameters
    G = {}
    syms = free
    g = {(a, b): sp.Symbol('g_%s_%s' % tuple(sorted((str(a), str(b))))) for a in syms for b in syms}
    def ip(u, v):  # bilinear form on linear combinations of the free vector symbols
        U = sp.Poly(u, *syms); Vv = sp.Poly(v, *syms)
        cu = {m[syms.index(s)] if False else None: 0 for s in syms}
        tot = 0
        for s1 in syms:
            for s2 in syms:
                tot += U.coeff_monomial(s1) * Vv.coeff_monomial(s2) * g[(s1, s2)]
        return sp.expand(tot)
    conds = [ip(*pX), ip(*pY)] if pX and pY else None
    # symmetric Gram: g(a,b) = g(b,a) by construction of names; solve the two conditions for the norms
    norms = [g[(s, s)] for s in syms]
    res = sp.solve(conds, [g[(syms[0], syms[1])]] + norms[:1], dict=True) if conds else None
    print('table %d: X = %s ; Y = %s ; X parallelogram %s ; Y parallelogram %s' % (t, X, Y, pX, pY))
    print('          orthogonality conditions %s  ->  %s' % (conds, res))
# (2) cube witness
def b3(v): return tuple((v // 3 ** i) % 3 for i in range(3))
X5, Y5, Z5 = (0, 1, 3, 4, 9), (0, 1, 4, 9, 10), (1, 4, 9, 10, 13)
def capfree(S): return not any(a + c == 2 * b for a, b, c in itertools.combinations(sorted(S), 3))
binary = all(set(b3(v)) <= {0, 1} for v in X5 + Y5 + Z5)
rows = [(a, b) for a in X5 for b in Y5 if a + b in Z5]
nocarry = all(all(p + q <= 1 for p, q in zip(b3(a), b3(b))) for a, b in rows)
vec_rows = sum(1 for a in X5 for b in Y5 if tuple(p + q for p, q in zip(b3(a), b3(b))) in {b3(c) for c in Z5})
print('cube witness: all digits binary %s; integer rows %d; vector rows %d; no carries in the rows %s; integer 3-AP-free X,Y,Z %s; vertices of {0,1}^3 lie on the sphere about (1/2,1/2,1/2) of radius^2 3/4' % (
    binary, len(rows), vec_rows, nocarry, [capfree(S) for S in (X5, Y5, Z5)]))
