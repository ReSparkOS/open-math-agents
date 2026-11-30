"""Room test: how much can a tile grow on an even q-grid if heights are free?
Peelability (every finite subset admits h with h(x)+h(z) > 2h(y) on nontrivial rows, equal h on half-period cousins)
is necessary for ANY admissible height, so cells that cannot be added keeping the set peelable are dead for every
construction that keeps the starting tile. Greedy: random order, add a cell iff the set still peels.
usage: room_test.py {ehps|three} q seed [phase-index]"""
import sys, time, json
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../three'); sys.path.insert(0, '../slant')
import corner_check as cc

which, q, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
phases = [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]
ph = phases[int(sys.argv[4]) if len(sys.argv) > 4 else 0]
EPS = 1e-7
i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
s = X1 + X2
if which == 'ehps':
    K = (((X1 > .5) & (s > 2 / 3) & (s < 7 / 6)) | ((X1 > .5) & (X2 < .5) & (s > 7 / 6 + EPS) & (s < 17 / 12)) |
         ((X1 < .5) & (X2 > .5) & (s > 7 / 6 + EPS) & (s < 17 / 12) & (2 * X1 + X2 > 1.5 + EPS)))
else:
    import three_check as tc
    old, new, *_ = tc.classify(X1, X2); K = old | new
K0 = K.copy()
core, _ = cc.peel(K); assert not core.any(), 'start set does not peel'
rng = np.random.default_rng(seed)
cand = np.flatnonzero(~K.ravel()); rng.shuffle(cand)
added = []; t0 = time.time(); log = open('room_%s_q%d_s%d_p%s.log' % (which, q, seed, sys.argv[4] if len(sys.argv) > 4 else 0), 'w')
for j, c in enumerate(cand):
    a, b = divmod(int(c), q)
    K[a, b] = True
    core, _ = cc.peel(K)
    if core.any(): K[a, b] = False
    else: added.append((a, b))
    if (j + 1) % 500 == 0 or j + 1 == len(cand):
        log.write('%d/%d tested, %d added, density %.5f -> %.5f [%.0fs]\n' % (j + 1, len(cand), len(added), K0.mean(), K.mean(), time.time() - t0)); log.flush()
# classify added cells
def quad(a, b):
    x1, x2 = X1[a, b], X2[a, b]
    return ('00' if x1 < .5 else '10') if x2 < .5 else ('01' if x1 < .5 else '11')
nbr = np.zeros_like(K0, dtype=int)
for da in (-1, 0, 1):
    for db in (-1, 0, 1):
        if da or db: nbr += np.roll(K0, (da, db), axis=(0, 1))
res = {'which': which, 'q': q, 'seed': seed, 'phase': ph, 'start': int(K0.sum()), 'start_density': float(K0.mean()),
       'added': len(added), 'final_density': float(K.mean()),
       'by_quadrant': {k: sum(1 for a, b in added if quad(a, b) == k) for k in ('00', '10', '01', '11')},
       'adjacent_to_start': sum(1 for a, b in added if nbr[a, b] > 0), 'far_from_start': sum(1 for a, b in added if nbr[a, b] == 0)}
log.write(json.dumps(res) + '\n'); log.close()
np.save('room_%s_q%d_s%d.npy' % (which, q, seed), K)
print(json.dumps(res))
