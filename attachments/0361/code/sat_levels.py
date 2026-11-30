"""Method A: SAT encoding by levels (Lemma 10.1 height function).
x_p = point p in F. h(p) in {0..K-1} by order encoding g[p][k] <=> h(p) >= k.
For every row (a, y, c), a != c, y = (a+c)/2:
   a, y, c in F  ->  h(y) < max(h(a), h(c)).
By Lemma 10.1, F is peelable iff such an h exists; ranks of distinct values
of h give a solution with K <= |F| levels, so K = target is complete for the
question 'is there a peelable F with |F| >= target'."""
import sys, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from group import Group

def build(G, target, K=None, layer_bounds=None, fixed_in=(), fixed_out=()):
    """layer_bounds: list of (points, lo, hi) cardinality constraints."""
    K = K or target
    pool = IDPool()
    x = [pool.id(('x', p)) for p in range(G.n)]
    g = [[None] + [pool.id(('g', p, k)) for k in range(1, K)] for p in range(G.n)]
    cnf = CNF()
    def ge(p, k):  # literal for h(p) >= k, or True/False constants
        if k <= 0: return True
        if k >= K: return False
        return g[p][k]
    for p in range(G.n):
        for k in range(1, K - 1):
            cnf.append([-g[p][k + 1], g[p][k]])
    for (a, y, c) in G.rows:
        for k in range(0, K):
            cl = [-x[a], -x[y], -x[c]]
            l = ge(y, k)
            if l is not True: cl.append(-l)
            for e in (a, c):
                m = ge(e, k + 1)
                if m is True: cl = None; break
                if m is not False: cl.append(m)
            if cl is not None: cnf.append(cl)
    card = CardEnc.atleast([x[p] for p in range(G.n)], bound=target, vpool=pool, encoding=EncType.seqcounter if G.n < 60 else EncType.totalizer)
    cnf.extend(card.clauses)
    for (pts, lo, hi) in (layer_bounds or []):
        lits = [x[p] for p in pts]
        if lo is not None and lo > 0:
            cnf.extend(CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.totalizer).clauses)
        if hi is not None and hi < len(pts):
            cnf.extend(CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.totalizer).clauses)
    for p in fixed_in: cnf.append([x[p]])
    for p in fixed_out: cnf.append([-x[p]])
    return cnf, x

def solve(cnf, x, solver='cadical195'):
    from pysat.solvers import Solver
    with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        if ok:
            m = set(l for l in s.get_model() if l > 0)
            return [i for i, v in enumerate(x) if v in m]
        return None

def max_size(G, start=1, verbose=True):
    best = None
    t = start
    while True:
        t0 = time.time()
        cnf, x = build(G, t)
        F = solve(cnf, x)
        if verbose: print(f"  target {t}: {'SAT' if F else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)
        if F is None: return best
        from group import mask
        assert G.peelable(mask(F)), "SAT model not peelable!"
        best = F; t = len(F) + 1

if __name__ == '__main__':
    mods = [int(a) for a in sys.argv[1:]]
    G = Group(mods)
    best = max_size(G)
    print(mods, 'max peelable size', len(best), sorted(best))
