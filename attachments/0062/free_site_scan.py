"""Free-site scan: grid sites outside the sampled published set S0 that can be added with NO deletion (S0 + x admissible),
reported with their distance to the nearest polygon edge, in grid steps and in torus units.  A discretization artefact
keeps a bounded distance in grid steps as q grows; a genuine continuum extension keeps a bounded distance in torus units.
usage: free_site_scan.py n [min_steps]"""
import sys, time, json
from fractions import Fraction as Q
exec(open('analyze_witness.py').read().split("W = json.load")[0])
src = open(sys.argv[0].replace('free_site_scan.py', 'shared_deletion_fast.py')).read()
peeler_src = src[src.index('class Peeler'):src.index('t0 = time.time()')]
n = int(sys.argv[1]); mins = float(sys.argv[2]) if len(sys.argv) > 2 else 0.0; q = 2 * n; ph = (Q(1, 7), Q(2, 11))
REG = source_regions()
pt = lambda i, j: ((i + ph[0]) / q, (j + ph[1]) / q)
ALL = [(i, j) for i in range(q) for j in range(q)]
S0 = [p for p in ALL if any(inside(R, pt(*p)) for R in REG)]; S0set = set(S0)
base = lambda p: (p[0] % n, p[1] % n)
exec(peeler_src)
def bd(p):
    a, b = pt(*p)
    return min(seg_dist((a + sx, b + sy), Rg[k], Rg[(k + 1) % len(Rg)]) for Rg in REG for k in range(len(Rg)) for sx in (-1, 0, 1) for sy in (-1, 0, 1)) * q
t0 = time.time()
cands = [p for p in ALL if p not in S0set]
dist = {p: bd(p) for p in cands}
free = [p for p in cands if dist[p] >= mins and Peeler(S0 + [p]).admissible()]
print('q=%d |S0|=%d outside sites %d; free sites (S0 + x admissible): %d  (%.0fs)' % (q, len(S0), len(cands), len(free), time.time() - t0))
buckets = {}
for p in free: buckets[int(dist[p])] = buckets.get(int(dist[p]), 0) + 1
print('  by distance to the nearest edge, floor(grid steps):', dict(sorted(buckets.items())))
far = sorted(free, key=lambda p: -dist[p])[:12]
for p in far:
    a, b = pt(*p)
    print('  farthest: grid %s (a, b) = (%.4f, %.4f)  %.2f steps = %.4f torus units' % (p, a, b, dist[p], dist[p] / q))
json.dump(dict(q=q, free=[[list(p), round(dist[p], 3)] for p in free]), open('free_sites_n%d.json' % n, 'w'))
