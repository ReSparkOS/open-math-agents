"""Board 0058 check: least number of deletions from the sampled published set S0 (q = 24, phase (1/7, 2/11)) needed to
admit given interior 00 sites, with ANY of the 166 old sites deletable.  Cap-free rank model (board 0045), CP-SAT.
Also enumerates all minimum deletion sets for the full cluster (no-good cuts on the deleted set), and re-verifies every
optimum with the exact greedy test."""
import sys, json, itertools, time
from fractions import Fraction as Q
from ortools.sat.python import cp_model
exec(open('analyze_witness.py').read().split("W = json.load")[0])
n = 12; q = 24; ph = (Q(1, 7), Q(2, 11))
REG = source_regions()
pt = lambda i, j: ((i + ph[0]) / q, (j + ph[1]) / q)
S0 = sorted((i, j) for i in range(q) for j in range(q) if any(inside(R, pt(i, j)) for R in REG))
INTERIOR = [(7, 11), (8, 11), (9, 10)]
base = lambda p: (p[0] % n, p[1] % n)
def triples(C):
    Cs = set(C); out = []
    L = sorted(C)
    for ia, a in enumerate(L):
        for c in L[ia + 1:]:
            if (a[0] + c[0]) % 2 or (a[1] + c[1]) % 2: continue
            b0 = ((a[0] + c[0]) // 2, (a[1] + c[1]) // 2)
            for di in (0, n):
                for dj in (0, n):
                    b = ((b0[0] + di) % q, (b0[1] + dj) % q)
                    if b in Cs and b != a and b != c: out.append((a, b, c))
    return out
def greedy_ok(Sset):
    present = set(Sset); alive = {}
    for p in Sset: alive.setdefault(base(p), []).append(p)
    while alive:
        for c, mem in list(alive.items()):
            if all(not (((2 * y[0] - x[0]) % q, (2 * y[1] - x[1]) % q) in present and x != y and ((2 * y[0] - x[0]) % q, (2 * y[1] - x[1]) % q) != x)
                   for y in mem for x in present):
                for p in mem: present.discard(p)
                del alive[c]; break
        else: return False
    return True
def min_deletions(add, enumerate_all=False, secs=300):
    C = S0 + list(add); tri = triples(C)
    classes = sorted(set(base(p) for p in C)); CID = {c: k for k, c in enumerate(classes)}
    m = cp_model.CpModel()
    keep = {p: m.NewBoolVar('k%d_%d' % p) for p in S0}
    t = [m.NewIntVar(0, len(classes) - 1, 't%d' % k) for k in range(len(classes))]
    for (a, b, c) in tri:
        clause = [keep[p].Not() for p in (a, b, c) if p in keep]
        ca, cb, cc = CID[base(a)], CID[base(b)], CID[base(c)]
        if ca != cb:
            u = m.NewBoolVar(''); m.Add(t[ca] < t[cb]).OnlyEnforceIf(u); clause.append(u)
        if cc != cb and cc != ca:
            w = m.NewBoolVar(''); m.Add(t[cc] < t[cb]).OnlyEnforceIf(w); clause.append(w)
        m.AddBoolOr(clause)
    m.Maximize(sum(keep.values()))
    for p in S0: m.AddHint(keep[p], 1)
    so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = secs; so.parameters.num_workers = 3
    r = so.Solve(m)
    if r != cp_model.OPTIMAL: return dict(status=so.StatusName(r))
    best = len(S0) - int(round(so.ObjectiveValue()))
    res = dict(status='OPTIMAL', min_deletions=best)
    if enumerate_all:
        m.ClearObjective(); m.ClearHints(); m.Add(sum(keep.values()) == len(S0) - best)
        sols = []
        while True:
            so2 = cp_model.CpSolver(); so2.parameters.max_time_in_seconds = secs; so2.parameters.num_workers = 3
            r2 = so2.Solve(m)
            if r2 not in (cp_model.OPTIMAL, cp_model.FEASIBLE): res['enumeration_end'] = so2.StatusName(r2); break
            D = sorted(p for p in S0 if not so2.Value(keep[p]))
            sols.append(D)
            m.AddBoolOr([keep[p] for p in D])   # no-good on this deletion set
        res['optimal_deletion_sets'] = sols
        res['greedy_recheck_all_admissible'] = all(greedy_ok(set(S0) - set(D) | set(add)) for D in sols)
    return res
t0 = time.time()
full = min_deletions(INTERIOR, enumerate_all=True)
print('all three interior sites: min deletions %s, status %s' % (full.get('min_deletions'), full['status']))
print('  number of minimum deletion sets: %d (enumeration ended %s); greedy recheck all admissible: %s'
      % (len(full.get('optimal_deletion_sets', [])), full.get('enumeration_end'), full.get('greedy_recheck_all_admissible')))
for D in full.get('optimal_deletion_sets', []): print('   ', D)
upper = {(10, 23), (11, 22), (22, 11), (23, 10)}
print('  minimum sets keeping all four upper-edge sites:', [D for D in full.get('optimal_deletion_sets', []) if not (set(D) & upper)])
print('  ChatGPT example (12,11),(13,10),(13,11),(15,9) admissible by greedy:', greedy_ok(set(S0) - {(12, 11), (13, 10), (13, 11), (15, 9)} | set(INTERIOR)))
for sub in [[(8, 11)], [(9, 10)], [(7, 11)], [(7, 11), (8, 11)], [(7, 11), (9, 10)], [(8, 11), (9, 10)]]:
    r = min_deletions(sub)
    print('only %s: min deletions %s (%s)' % (sub, r.get('min_deletions'), r['status']))
print('done in %.0fs' % (time.time() - t0))
