"""Adaptive row-certificate experiment (ChatGPT's Grid-scale.md, 'What to count'), implemented independently.
For a progression-free grid, freeze k rows; every other row j gets capacity = largest 1-D progression-free subset of the
columns of row j not ruled out by a triple with two frozen points; bound = frozen points + sum of capacities.
The adaptive bound of a grid is the minimum of that bound over all choices of k rows.
usage: adaptive.py m G [k ...]   (G = the exact maximum; enumerates ALL grids of size G)"""
import sys, json, time, itertools, collections
from ortools.sat.python import cp_model
from gridmax import triples

def enumerate_max(m, G, limit=3000):
    model = cp_model.CpModel()
    v = {(x, y): model.NewBoolVar('p_%d_%d' % (x, y)) for x in range(m) for y in range(m)}
    for a, b, c in triples(m): model.AddBoolOr([v[a].Not(), v[b].Not(), v[c].Not()])
    model.Add(sum(v.values()) == G)
    sols = []
    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            sols.append(tuple(sum(self.Value(v[x, y]) << y for y in range(m)) for x in range(m)))
    s = cp_model.CpSolver(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1; s.parameters.max_time_in_seconds = limit
    st = s.Solve(model, CB())
    return sols, s.StatusName(st)

def free_rows(m):
    return [mask for mask in range(1 << m) if not any(mask & (mask >> h) & (mask >> (2 * h)) for h in range(1, m))]

def capacity_table(m):
    rows = free_rows(m); cap = [0] * (1 << m)
    for allowed in range(1 << m):
        cap[allowed] = max(bin(r).count('1') for r in rows if r & ~allowed == 0)
    return cap

def blocked_mask(m, grid, frozen, j):
    """columns c of row j such that (j,c) forms a 3-AP with two points lying in two different frozen rows"""
    b = 0
    for i1 in frozen:
        for i2 in frozen:
            if i1 == i2: continue
            # j as the far endpoint: i1, i2, j equally spaced  ->  c = 2*c2 - c1
            if j == 2 * i2 - i1:
                for c1 in range(m):
                    if grid[i1] >> c1 & 1:
                        for c2 in range(m):
                            if grid[i2] >> c2 & 1 and 0 <= 2 * c2 - c1 < m: b |= 1 << (2 * c2 - c1)
            # j as the midpoint of i1 < i2
            if i1 < i2 and 2 * j == i1 + i2:
                for c1 in range(m):
                    if grid[i1] >> c1 & 1:
                        for c2 in range(m):
                            if grid[i2] >> c2 & 1 and (c1 + c2) % 2 == 0: b |= 1 << ((c1 + c2) // 2)
    return b

def adaptive_bound(m, grid, k, cap):
    full = (1 << m) - 1; best = None; arg = None
    for frozen in itertools.combinations(range(m), k):
        bd = sum(bin(grid[i]).count('1') for i in frozen)
        for j in range(m):
            if j not in frozen: bd += cap[full & ~blocked_mask(m, grid, frozen, j)]
        if best is None or bd < best: best, arg = bd, frozen
    return best, arg

if __name__ == '__main__':
    m, G = int(sys.argv[1]), int(sys.argv[2]); ks = [int(x) for x in sys.argv[3:]] or [m // 2]
    t = time.time(); sols, st = enumerate_max(m, G); cap = capacity_table(m)
    out = dict(m=m, G=G, enumeration=st, grids=len(sols), seconds_enum=round(time.time() - t, 1), k={})
    for k in ks:
        dist = collections.Counter(); worst = None
        for g in sols:
            b, arg = adaptive_bound(m, g, k, cap); dist[b] += 1
            if worst is None or b > worst[0]: worst = (b, arg, [''.join('#' if r >> y & 1 else '.' for y in range(m)) for r in g])
        out['k'][k] = dict(distribution=dict(sorted(dist.items())), worst=worst)
    out['seconds_total'] = round(time.time() - t, 1)
    json.dump(sols, open('maxgrids_%d.json' % m, 'w'))
    print(json.dumps(out))
