import numpy as np, sys
from slack_map import tile, cl, h, C, TAU
for q in map(int, sys.argv[1:]):
    z = np.load('slack_q%d.npz' % q); D = tile(q)
    cand = z['cand']; c1, c2 = cand[:, 0], cand[:, 1]
    t1, t2 = D['t1'][c1, c2], D['t2'][c1, c2]; n, a, b = D['n'][c1, c2], D['a'][c1, c2], D['b'][c1, c2]
    strip = D['strip'][c1, c2]
    zm = n * (C - a / 2) - (1 + TAU) * h * (C - a)          # Z margin (>0 inside Z)
    for key in ('new_ok', 'mid_ok', 'old_ok'):
        ok = z[key]
        print('q=%d %s: %d points' % (q, key, ok.sum()))
        for tg in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            m = ok & (t1 == tg[0]) & (t2 == tg[1])
            if m.sum() == 0: continue
            # distance (in cells) to the nearest tile point
            T = D['P'] | D['Q']; tp = np.argwhere(T)
            pts = cand[m]
            dd = np.array([np.min(np.max(np.abs(((tp - p + q // 2) % q) - q // 2), axis=1)) for p in pts])
            print('   tag %s: %5d pts, in strip base %d, Z-margin<0.01: %d; cells to nearest tile point: max %d, mean %.2f' %
                  (tg, m.sum(), (m & strip).sum(), (m & strip & (np.abs(zm) < 0.01)).sum(), dd.max(), dd.mean()))
