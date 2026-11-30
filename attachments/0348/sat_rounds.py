"""Method A' (used for the main runs): SAT encoding of parallel peeling rounds.
s[p][0] = x_p (p in F); s[p][k] = p survives the first k rounds; s[p][R] = false.
Soundness (removed points were exposed):  s[p][k] & s[a][k] & s[c][k] -> s[p][k+1]
   for every row (a, p, c), a != c, p = (a+c)/2.   Monotone: s[p][k+1] -> s[p][k].
Optional canonical direction (exposed points are removed, so rounds are forced):
   s[p][k+1] -> OR_rows t[a,c,k],  t <-> s[a][k] & s[c][k].
Completeness: a peelable set with n points empties in at most n parallel rounds,
so R = target is complete for 'exists peelable F with |F| >= target'."""
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType

def build(G, target, R=None, canon=True, layer_bounds=None, fixed_in=(), fixed_out=(),
          total=True, pool=None, cnf=None):
    R = R or target
    pool = pool or IDPool()
    cnf = cnf if cnf is not None else CNF()
    s = [[pool.id(('s', p, k)) for k in range(R)] for p in range(G.n)]
    x = [s[p][0] for p in range(G.n)]
    def S(p, k): return s[p][k] if k < R else None
    rows_by_mid = [[] for _ in range(G.n)]
    for (a, y, c) in G.rows: rows_by_mid[y].append((a, c))
    for p in range(G.n):
        for k in range(R - 1):
            cnf.append([-s[p][k + 1], s[p][k]])
    for p in range(G.n):
        for (a, c) in rows_by_mid[p]:
            for k in range(R):
                nxt = S(p, k + 1)
                cl = [-s[p][k], -s[a][k], -s[c][k]] + ([nxt] if nxt else [])
                cnf.append(cl)
    if canon:
        for p in range(G.n):
            for k in range(R - 1):
                ts = []
                for (a, c) in rows_by_mid[p]:
                    t = pool.id(('t', a, c, k))
                    if t not in _made:
                        _made.add(t)
                        cnf.append([-t, s[a][k]]); cnf.append([-t, s[c][k]])
                        cnf.append([t, -s[a][k], -s[c][k]])
                    ts.append(t)
                cnf.append([-s[p][k + 1]] + ts)
    if total:
        cnf.extend(CardEnc.atleast(x, bound=target, vpool=pool, encoding=EncType.totalizer).clauses)
    for (pts, lo, hi) in (layer_bounds or []):
        lits = [x[p] for p in pts]
        if lo:
            cnf.extend(CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.totalizer).clauses)
        if hi is not None and hi < len(pts):
            cnf.extend(CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.totalizer).clauses)
    for p in fixed_in: cnf.append([x[p]])
    for p in fixed_out: cnf.append([-x[p]])
    return cnf, x, pool

_made = set()
