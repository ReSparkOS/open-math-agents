"""Addable cells for the FLAT record tile: y with tile+{y} peelable (any heights). Restricted to a chosen quadrant
(default the zero quadrant x1,x2<1/2), with the distance (in cells) from the tile. usage: addable_flat.py q [phase] [quad]"""
import sys, time, json
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../trade')
import corner_check as cc, flat_check as fc
q = int(sys.argv[1]); pi = int(sys.argv[2]) if len(sys.argv) > 2 else 0; quad = sys.argv[3] if len(sys.argv) > 3 else '00'
ph = [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)][pi]
i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
old, new, t1, t2, w1, w2, a, b, n, *_ = fc.classify(X1, X2); K = old | new
assert not cc.peel(K)[0].any()
mask = {'00': (X1 < .5) & (X2 < .5), 'all': np.ones(K.shape, bool)}[quad]
A0 = np.zeros_like(K); t0 = time.time()
for c in np.flatnonzero((mask & ~K).ravel()):
    x, y = divmod(int(c), q); K[x, y] = True
    if not cc.peel(K)[0].any(): A0[x, y] = True
    K[x, y] = False
dist = np.full(K.shape, 99); cur = K.copy(); d = 0
while not cur.all() and d < 98:
    d += 1; nxt = cur.copy()
    for u in (-1, 0, 1):
        for v in (-1, 0, 1): nxt |= np.roll(cur, (u, v), axis=(0, 1))
    dist[nxt & ~cur] = d; cur = nxt
hist = {int(k): int(((dist == k) & A0).sum()) for k in range(1, 9)}
far = A0 & (dist > 2)
res = {'q': q, 'phase': pi, 'quad': quad, 'tile_density': float(K.mean()), 'candidates': int((mask & ~K).sum()), 'addable': int(A0.sum()),
       'by_distance': hist, 'beyond_2_cells': int(far.sum()), 'seconds': round(time.time() - t0),
       'far_examples_(a,n)': [(round(float(a[p]), 4), round(float(n[p]), 4)) for p in map(tuple, np.argwhere(far)[:8])]}
np.save('addable_flat_q%d_p%d_%s.npy' % (q, pi, quad), A0); print(json.dumps(res))
