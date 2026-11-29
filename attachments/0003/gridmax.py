"""Exact maximum size G(m) of a subset of the m x m integer grid with no three distinct points P, Q, R with P + R = 2Q
(three-term arithmetic progressions in every direction), by CP-SAT. Independent of ChatGPT's row backtracking.
usage: gridmax.py m [time_limit_seconds]"""
import sys, json, time
from ortools.sat.python import cp_model

def triples(m):
    T = []
    for x1 in range(m):
        for y1 in range(m):
            for x2 in range(m):
                for y2 in range(m):
                    if (x1, y1) < (x2, y2) and (x1 + x2) % 2 == 0 and (y1 + y2) % 2 == 0:
                        T.append(((x1, y1), ((x1 + x2) // 2, (y1 + y2) // 2), (x2, y2)))
    return T

def solve(m, limit=3600, workers=4, lower=None):
    model = cp_model.CpModel()
    v = {(x, y): model.NewBoolVar('p_%d_%d' % (x, y)) for x in range(m) for y in range(m)}
    for a, b, c in triples(m):
        model.AddBoolOr([v[a].Not(), v[b].Not(), v[c].Not()])
    # symmetry breaking (dihedral group of the square): lexicographic leader is hard in CP-SAT; use a light one:
    # the count in the top half is at least the count in the bottom half, same for left/right.
    top = sum(v[x, y] for x in range(m // 2) for y in range(m)); bot = sum(v[x, y] for x in range(m - m // 2, m) for y in range(m))
    lef = sum(v[x, y] for x in range(m) for y in range(m // 2)); rig = sum(v[x, y] for x in range(m) for y in range(m - m // 2, m))
    model.Add(top >= bot); model.Add(lef >= rig)
    total = sum(v.values())
    if lower: model.Add(total >= lower)
    model.Maximize(total)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = limit; s.parameters.num_workers = workers
    t = time.time(); st = s.Solve(model)
    grid = [''.join('#' if s.Value(v[x, y]) else '.' for y in range(m)) for x in range(m)] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return dict(m=m, status=s.StatusName(st), value=int(s.ObjectiveValue()) if grid else None, bound=int(s.BestObjectiveBound()), seconds=round(time.time() - t, 1), grid=grid)

def check(grid):
    m = len(grid); P = {(x, y) for x in range(m) for y in range(m) if grid[x][y] == '#'}
    return all(not (((x1 + x2) % 2 == 0 and (y1 + y2) % 2 == 0) and (((x1 + x2) // 2, (y1 + y2) // 2) in P))
               for (x1, y1) in P for (x2, y2) in P if (x1, y1) < (x2, y2))

if __name__ == '__main__':
    m = int(sys.argv[1]); limit = float(sys.argv[2]) if len(sys.argv) > 2 else 3600
    r = solve(m, limit)
    r['verified_free'] = bool(r['grid'] and check(r['grid']))
    print(json.dumps(r)); sys.stdout.flush()
