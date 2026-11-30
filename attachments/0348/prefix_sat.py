"""Exact decision: is there a peelable F in G with |F| >= target (optionally with
layer cardinality bounds)? Split on the orbit (under the affine group) of the first
k points of a deletion sequence; for each case, SAT with the rounds encoding."""
import sys, time, json
from pysat.solvers import Solver
from group import Group, mask
import sat_rounds

def case_cnf(G, target, prefix, layer_bounds=None, canon=True):
    sat_rounds._made.clear()
    k = len(prefix)
    cnf, x, pool = sat_rounds.build(G, target - k, R=target - k, canon=canon,
                                    layer_bounds=None, fixed_out=prefix, total=True)
    from pysat.card import CardEnc, EncType
    for (pts, lo, hi) in (layer_bounds or []):
        inpre = sum(1 for p in prefix if p in pts)
        lits = [x[p] for p in pts if p not in prefix]
        if lo is not None and lo - inpre > 0:
            cnf.extend(CardEnc.atleast(lits, bound=lo - inpre, vpool=pool, encoding=EncType.totalizer).clauses)
        if hi is not None and hi - inpre < len(lits):
            if hi - inpre < 0: return None, x
            cnf.extend(CardEnc.atmost(lits, bound=hi - inpre, vpool=pool, encoding=EncType.totalizer).clauses)
    pairs_by_mid = [[] for _ in range(G.n)]
    for (a, y, c) in G.rows: pairs_by_mid[y].append((a, c))
    for i, p in enumerate(prefix):
        earlier = set(prefix[:i]); later = set(prefix[i + 1:])
        for (a, c) in pairs_by_mid[p]:
            if a in earlier or c in earlier: continue
            if a in later and c in later: return None, x  # p_i not exposed: impossible case
            if a in later: cnf.append([-x[c]])
            elif c in later: cnf.append([-x[a]])
            else: cnf.append([-x[a], -x[c]])
    return cnf, x

def solve_case(G, target, prefix, layer_bounds=None, canon=True, proof=None):
    cnf, x = case_cnf(G, target, prefix, layer_bounds, canon)
    if cnf is None: return 'TRIVIAL-UNSAT', None, 0.0
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        ok = s.solve()
        dt = time.time() - t0
        if ok:
            m = set(l for l in s.get_model() if l > 0)
            F = sorted(set(i for i in range(G.n) if x[i] in m) | set(prefix))
            return 'SAT', F, dt
        return 'UNSAT', None, dt
