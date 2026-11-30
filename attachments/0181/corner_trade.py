"""Corner trade test: start from the record tile WITHOUT its zero-tag patch (old part + one-bit sheets), then grow greedily
(peelability, i.e. any heights) with a priority order over the two empty corners: '00' = (0,1/2)^2, '11' = [1/2,1)^2.
orders: 00first, 11first, mixed (both corners interleaved at random), then all other cells. Reports cells gained per
corner that are more than 2 cells from the start (interior room), and the total.  usage: corner_trade.py q order seed"""
import sys, time, json
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../three'); sys.path.insert(0, '../slant')
import corner_check as cc, three_check as tc
q, order, seed = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
ph = (1 / 7, 2 / 11); i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
old, new, t1, t2, *_ = tc.classify(X1, X2)
zero = new & (t1 == 0) & (t2 == 0)
K0 = (old | new) & ~zero; K = K0.copy()
assert not cc.peel(K)[0].any()
dist = np.full(K.shape, 99); cur = K0.copy(); d = 0
while not cur.all() and d < 98:
    d += 1; nxt = cur.copy()
    for x in (-1, 0, 1):
        for y in (-1, 0, 1): nxt |= np.roll(cur, (x, y), axis=(0, 1))
    dist[nxt & ~cur] = d; cur = nxt
c00 = (X1 < .5) & (X2 < .5); c11 = (X1 >= .5) & (X2 >= .5)
rng = np.random.default_rng(seed)
def cells(mask): idx = np.flatnonzero((mask & ~K0).ravel()); rng.shuffle(idx); return list(idx)
if order == '00first': seq = cells(c00) + cells(c11)
elif order == '11first': seq = cells(c11) + cells(c00)
else: seq = cells(c00 | c11)
seq += cells(~(c00 | c11))
t0 = time.time()
for c in seq:
    a, b = divmod(int(c), q); K[a, b] = True
    if cc.peel(K)[0].any(): K[a, b] = False
add = K & ~K0; far = add & (dist > 2)
res = {'q': q, 'order': order, 'seed': seed, 'start_density_no_zero_patch': float(K0.mean()), 'record_zero_patch_cells': int(zero.sum()),
       'final_density': float(K.mean()), 'added': int(add.sum()),
       'far_00': int((far & c00).sum()), 'far_11': int((far & c11).sum()), 'far_other': int((far & ~(c00 | c11)).sum()),
       'added_00': int((add & c00).sum()), 'added_11': int((add & c11).sum()), 'seconds': round(time.time() - t0)}
np.save('corner_%s_q%d_s%d.npy' % (order, q, seed), K); print(json.dumps(res))
