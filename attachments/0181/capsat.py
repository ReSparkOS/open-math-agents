"""Clean-room SAT check of the finite capacities behind the planar ceiling (written from the definitions only).
A finite set F in an odd-order abelian group is peelable iff it can be emptied by repeatedly deleting exposed points
(no point that is the midpoint of two distinct points of F). Equivalently there are deletion rounds r(v) >= 1 with
min(r(x), r(z)) < r(y) for every row x+z = 2y, x != z, inside F. Encoding: g[v][k] = [v in F and r(v) >= k], k = 1..R.
Row clause for each k: not( r(y) = k and r(x) >= k and r(z) >= k ). Symmetry: a first-round point is translated to 0.
usage: capsat.py H7 m           -> max peelable subset of (Z/7)^2 has >= m points? (SAT/UNSAT)
       capsat.py H7xZ3 m cap    -> (Z/7)^2 x Z/3 with each layer <= cap, at least m points?"""
import sys, time, itertools
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def group(name):
    if name == 'H7':
        pts = [(a, b) for a in range(7) for b in range(7)]
        mid = lambda x, z: tuple((4 * (x[i] + z[i])) % 7 for i in range(2))
        layer = lambda p: 0
    else:
        pts = [(a, b, t) for t in range(3) for a in range(7) for b in range(7)]
        def mid(x, z):  # componentwise inverse of 2: 4 mod 7, 2 mod 3
            return ((4 * (x[0] + z[0])) % 7, (4 * (x[1] + z[1])) % 7, (2 * (x[2] + z[2])) % 3)
        layer = lambda p: p[2]
    idx = {p: i for i, p in enumerate(pts)}
    rows = [(idx[x], idx[mid(x, z)], idx[z]) for x, z in itertools.combinations(pts, 2)]
    return pts, idx, rows, layer

def build(name, m, R, cap=None):
    pts, idx, rows, layer = group(name)
    pool = IDPool(); g = lambda v, k: pool.id(('g', v, k)); cnf = CNF()
    n = len(pts)
    for v in range(n):
        for k in range(1, R): cnf.append([-g(v, k + 1), g(v, k)])
    for (x, y, z) in rows:
        for k in range(1, R + 1):
            cl = [-g(y, k), -g(x, k), -g(z, k)]
            if k < R: cl.append(g(y, k + 1))
            cnf.append(cl)
    zero = idx[(0,) * len(pts[0])]
    cnf.append([g(zero, 1)]); cnf.append([-g(zero, 2)])          # a first-round point sits at the origin
    chosen = [g(v, 1) for v in range(n)]
    cnf.extend(CardEnc.atleast(chosen, bound=m, vpool=pool, encoding=EncType.seqcounter).clauses)
    if cap is not None:
        for t in range(3):
            lits = [g(v, 1) for v in range(n) if layer(pts[v]) == t]
            cnf.extend(CardEnc.atmost(lits, bound=cap, vpool=pool, encoding=EncType.seqcounter).clauses)
    return cnf, pts, g, rows

def check_solution(model_set, pts, rows):
    """independent peeling check of a found set"""
    F = set(model_set)
    while F:
        exposed = [v for v in F if not any(y == v and x in F and z in F for (x, y, z) in rows)]
        if not exposed: return False
        F -= set(exposed)
    return True

if __name__ == '__main__':
    name, m = sys.argv[1], int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else None
    R = m
    t0 = time.time(); cnf, pts, g, rows = build(name, m, R, cap)
    print('%s m=%d R=%d cap=%s: %d vars, %d clauses [%.1fs]' % (name, m, R, cap, cnf.nv, len(cnf.clauses), time.time() - t0)); sys.stdout.flush()
    with Solver(name='cd19', bootstrap_with=cnf.clauses) as s:
        ok = s.solve(); dt = time.time() - t0
        if ok:
            model = set(l for l in s.get_model() if l > 0)
            F = [v for v in range(len(pts)) if g(v, 1) in model]
            print('SAT: peelable set of size %d found (independent peel check: %s) [%.1fs]' % (len(F), check_solution(F, pts, rows), dt))
            print('set:', [pts[v] for v in F])
        else:
            print('UNSAT: no peelable set of size >= %d [%.1fs]' % (m, dt))
