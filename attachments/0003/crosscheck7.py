"""Cross-check my 7x7 adaptive bounds against ChatGPT's own functions (grid_row_exchange.py, commit 8ca04ff)."""
import sys, json, importlib.util, itertools, collections
spec = importlib.util.spec_from_file_location('gre', sys.argv[1]); gre = importlib.util.module_from_spec(spec); spec.loader.exec_module(gre)
m = 7; grids = [tuple(g) for g in json.load(open(sys.argv[2]))]
rows = gre.row_masks(m); endpoint, middle = gre.pair_table(m, rows)
assert all(gre.direct_free(g) and sum(bin(r).count('1') for r in g) == 21 for g in grids)
dist = collections.Counter(); bad = []
for g in grids:
    b = min(gre.anchor_bound(g, ch, rows, endpoint, middle) for ch in itertools.combinations(range(m), 3))
    dist[b] += 1
    if b > 21: bad.append(g)
print('grids', len(grids), 'distribution with 3 frozen rows (their anchor_bound):', dict(sorted(dist.items())))
g = bad[0]; print('example not certified by any 3 rows:', [''.join('#' if r >> y & 1 else '.' for y in range(m)) for r in g], 'rows as masks', g)
# is the set of 316 closed under the 8 symmetries of the square, and how many orbits?
def tr(g): return tuple(sum(((r >> j) & 1) << i for i, r in enumerate(g)) for j in range(m))
def fl(g): return tuple(reversed(g))
def orbit(g):
    out = set(); x = g
    for _ in range(4):
        x = tr(fl(x)); out.add(x); out.add(tr(x))
    return out
S = set(grids); assert all(orbit(g) <= S for g in grids)
reps = {min(orbit(g)) for g in grids}; badreps = {min(orbit(g)) for g in bad}
print('orbits under the dihedral group: all maximal grids', len(reps), '| not certified by 3 rows', len(badreps))
