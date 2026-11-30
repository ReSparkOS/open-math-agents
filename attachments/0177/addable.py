"""A0 = cells y with K0 + {y} peelable. Peelability is inherited by subsets, so every region R that can be added to K0
(K0 + R peelable) lies inside A0: |A0| bounds all purely additive room. usage: addable.py {ehps|three} q [phase-index]"""
import sys, time, json
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../three'); sys.path.insert(0, '../slant')
import corner_check as cc
which, q = sys.argv[1], int(sys.argv[2]); pi = int(sys.argv[3]) if len(sys.argv) > 3 else 0
ph = [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)][pi]
i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij'); s = X1 + X2; E = 1e-7
if which == 'ehps':
    K = (((X1 > .5) & (s > 2 / 3) & (s < 7 / 6)) | ((X1 > .5) & (X2 < .5) & (s > 7 / 6 + E) & (s < 17 / 12)) |
         ((X1 < .5) & (X2 > .5) & (s > 7 / 6 + E) & (s < 17 / 12) & (2 * X1 + X2 > 1.5 + E)))
else:
    import three_check as tc
    old, new, *_ = tc.classify(X1, X2); K = old | new
A0 = np.zeros_like(K); t0 = time.time()
for c in np.flatnonzero(~K.ravel()):
    a, b = divmod(int(c), q); K[a, b] = True
    core, _ = cc.peel(K)
    if not core.any(): A0[a, b] = True
    K[a, b] = False
nb = sum(np.roll(K, (x, y), axis=(0, 1)) for x in (-1, 0, 1) for y in (-1, 0, 1) if x or y)
# distance (in cells, chessboard, with wrap) from the start set, by repeated dilation
dist = np.full(K.shape, 99); cur = K.copy(); d = 0
while not cur.all() and d < 98:
    d += 1; nxt = cur.copy()
    for x in (-1, 0, 1):
        for y in (-1, 0, 1): nxt |= np.roll(cur, (x, y), axis=(0, 1))
    dist[nxt & ~cur] = d; cur = nxt
hist = {int(k): int(((dist == k) & A0).sum()) for k in range(1, 8)}
res = {'which': which, 'q': q, 'phase': pi, 'start_density': float(K.mean()), 'addable': int(A0.sum()), 'addable_density': float(A0.mean()),
       'by_distance_cells': hist, 'beyond_2_cells': int(((dist > 2) & A0).sum()), 'seconds': round(time.time() - t0)}
np.save('addable_%s_q%d_p%d.npy' % (which, q, pi), A0); print(json.dumps(res))
