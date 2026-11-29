'''Independent check of the planar certificate in board 0042 (grid-measurable-prices.json), written from the
argument in Circle-and-planar-obstructions.md, not from ChatGPT's code.

Claim: every admissible finite subset of the 1,236 refined positions (2x+s, 2y+t), s,t in {0,1}, of the 309 cells
(x, y) of the published Z_32^2 set, inside (Z/64)^2, misses at least 44 positions; hence mu(S cap W) <= 1192/4096.
Each certificate entry is a weighted 1-D midpoint dual on one coarse row/column, used on both refined lines.
Checks: (1) every row x + z = 2y (mod 64) with all points allowed; (2) integer weights > 0 cancel every height;
(3) some row has x != z (positive right side); (4) fractional packing: total price through any position <= 1;
(5) total price = 44. Then a CP-SAT minimum hitting set of the 76 supports, as a second, exact count.'''
import json, sys
from fractions import Fraction as F
from collections import defaultdict
from ortools.sat.python import cp_model
pts = json.load(open(sys.argv[1]))['removal_order']; cert = json.load(open(sys.argv[2]))
q = cert['q']; M = 2 * q
for orient in (0, 1):
    cells = set((p[orient], p[1 - orient]) for p in pts)          # (coordinate 0, coordinate 1)
    allowed = set((2 * a + s, 2 * b + t) for a, b in cells for s in (0, 1) for t in (0, 1))
    ok = True; load = defaultdict(F); supports = []; total = F(0); bad = []
    for k, e in enumerate(cert['prices']):
        ax, fx, w = e['axis'], e['fixed'], F(e['weight'])
        coef = defaultdict(int); distinct = False
        for x, y, z, c in e['dual']:
            if c <= 0 or (x + z - 2 * y) % M: bad.append((k, 'row', (x, y, z, c))); continue
            coef[x] += c; coef[z] += c; coef[y] -= 2 * c
            distinct |= (x % M != z % M)
        if any(v for v in coef.values()) or not distinct: bad.append((k, 'dual does not cancel or has no strict row'))
        for t in (0, 1):
            line = 2 * fx + t
            pos = [(i % M, line) if ax == 0 else (line, i % M) for i in e['indices']]
            used = set()
            for x, y, z, c in e['dual']:
                used |= {x % M, y % M, z % M}
            if not used <= set(i % M for i in e['indices']): bad.append((k, 'dual uses a point outside indices'))
            if not all(p in allowed for p in pos): ok = False
            supp = frozenset(pos)
            supports.append(supp); total += w
            for p in supp: load[p] += w
    print('orientation %d: all positions allowed: %s, entries with problems: %d' % (orient, ok, len(bad)))
    if ok and not bad: break
assert ok and not bad, bad[:5]
print('allowed positions', len(allowed), '(4 x %d cells)' % len(cells))
print('obstructions', len(supports), 'total price', total, 'max price through one position', max(load.values()))
assert total == 44 and max(load.values()) <= 1
print('=> every admissible subset of the allowed positions misses >= 44; area <= (%d - 44)/%d = %s' % (len(allowed), M * M, F(len(allowed) - 44, M * M)))
mdl = cp_model.CpModel(); v = {p: mdl.NewBoolVar('') for p in allowed}
for s in supports: mdl.AddBoolOr([v[p] for p in s])
mdl.Minimize(sum(v.values())); so = cp_model.CpSolver(); so.parameters.max_time_in_seconds = 120; so.parameters.num_workers = 2
r = so.Solve(mdl)
print('exact minimum hitting set of the 76 supports: %s %d (bound %d)' % (so.StatusName(r), so.ObjectiveValue(), so.BestObjectiveBound()))
