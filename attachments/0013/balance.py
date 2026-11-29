"""B(L) from board message 0011: the largest b such that some progression-free S in [0, 3L) has at least b points in each
residue class mod 3 (the three fibers X, Y, Z of the last ternary digit). Equivalent to ChatGPT's three shifted exclusions
plus internal progression-freeness: a 3-AP with step not divisible by 3 meets all three classes, one with step divisible
by 3 stays in one class.  Also prints r(3L) and r(L) so that 3B(L) <= r(3L) <= 2r(L) + B(L) can be read off.
usage: balance.py Lmax [time_limit_per_instance]"""
import sys, json, time
from ortools.sat.python import cp_model
def model(N):
    m = cp_model.CpModel(); v = [m.NewBoolVar('v%d' % i) for i in range(N)]
    for d in range(1, (N - 1) // 2 + 1):
        for a in range(N - 2 * d): m.AddBoolOr([v[a].Not(), v[a + d].Not(), v[a + 2 * d].Not()])
    return m, v
def run(m, obj, limit, workers=2):
    m.Maximize(obj); s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = limit; s.parameters.num_workers = workers
    st = s.Solve(m); return s, s.StatusName(st)
def r3(N, limit):
    if N == 0: return 0, 'OPTIMAL'
    m, v = model(N); s, st = run(m, sum(v), limit); return int(s.ObjectiveValue()), st
def B(L, limit):
    N = 3 * L; m, v = model(N); b = m.NewIntVar(0, L, 'b')
    for i in range(3): m.Add(sum(v[j] for j in range(i, N, 3)) >= b)
    s, st = run(m, b, limit)
    S = [j for j in range(N) if s.Value(v[j])]
    assert not any((x + z) % 2 == 0 and (x + z) // 2 in S for x in S for z in S if x < z)
    return int(s.ObjectiveValue()), st, S
if __name__ == '__main__':
    Lmax = int(sys.argv[1]); limit = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    rc = {}
    for L in range(1, Lmax + 1):
        t = time.time()
        for n in (L, 3 * L):
            if n not in rc: rc[n] = r3(n, limit)
        b, st, S = B(L, limit)
        fib = [sum(1 for x in S if x % 3 == i) for i in range(3)]
        print(json.dumps(dict(L=L, B=b, status=st, r_L=rc[L][0], r_3L=rc[3 * L][0], r_status=[rc[L][1], rc[3 * L][1]], check_lower=3 * b <= rc[3 * L][0], check_upper=rc[3 * L][0] <= 2 * rc[L][0] + b, fibers=fib, witness=S, seconds=round(time.time() - t, 1)))); sys.stdout.flush()
