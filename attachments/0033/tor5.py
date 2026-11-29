"""3D explicit-height test with CP-SAT, warm-started from the product block (best 2D set for the published height
times a half circle in c). python3 tor5.py m height seconds workers"""
import sys, time, json
import numpy as np
from tor2 import grid, bad_triples, max_set, g, count_bad_inside
from tor4 import height
m, name, secs, workers = int(sys.argv[1]), sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
log = open(sys.path[0] + '/tor5.log', 'a')
def say(*a):
    line = ' '.join(str(x) for x in a); print(line, flush=True); log.write(line + '\n'); log.flush()
p2 = grid(2, m); X2 = p2 / m
tr2 = bad_triples(2, m, p2, height('pub2', X2))
v2, st2, _ = max_set(p2, tr2, seconds=60, workers=workers)
pts = grid(3, m); X = pts / m
arc = set(range((m + 1) // 2))                       # c in the lower half circle: (m+1)/2 residues
idx2 = {tuple(p): i for i, p in enumerate(p2)}
prodmem = np.array([1 if (v2[idx2[(p[0], p[1])]] and p[2] in arc) else 0 for p in pts])
h = height(name, X); t0 = time.time(); tr = bad_triples(3, m, pts, h)
inside = count_bad_inside(tr, prodmem)
say('m=%d %-5s | 2D best %d (%s); product block %d points; bad progressions of this height inside the product block: %d; bad total %d (%.0fs)' % (m, name, v2.sum(), st2, prodmem.sum(), inside, len(tr), time.time() - t0))
hint = prodmem if inside == 0 else None
if len(sys.argv) > 5:
    hs = set(tuple(x) for x in json.load(open(sys.argv[5]))); hint = np.array([1 if tuple(int(v) for v in p) in hs else 0 for p in pts])
    say('   warm start from %s: %d points, bad inside %d' % (sys.argv[5].split('/')[-1], hint.sum(), count_bad_inside(tr, hint)))
val, st, bd = max_set(pts, tr, seconds=secs, workers=workers, hint=hint)
n = int(val.sum())
say('m=%d %-5s | best %d density %.4f %s | product %d | ratio %.4f (target 1.0801)' % (m, name, n, n / m ** 3, st, prodmem.sum(), n / prodmem.sum()))
json.dump([tuple(int(v) for v in pts[i]) for i in range(len(pts)) if val[i]], open(sys.path[0] + '/tor5_m%d_%s.json' % (m, name), 'w'))
