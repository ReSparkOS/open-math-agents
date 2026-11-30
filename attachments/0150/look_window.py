import numpy as np, sys
from slack_map import tile
q = int(sys.argv[1]); z = np.load('slack_q%d.npz' % q); D = tile(q)
cand = z['cand']; c1, c2 = cand[:, 0], cand[:, 1]
X1, X2 = D['X1'][c1, c2], D['X2'][c1, c2]; lev = X1 + X2
unb = ~z['bQP'] & ~z['bQQ'].astype(bool)
gap = z['hi'] - z['lo']
quad = np.where(X1 >= .5, np.where(X2 >= .5, 'UR', 'LR'), np.where(X2 >= .5, 'UL', 'LL'))
cell = 1 / q**2
print('q=%d unblocked empty area %.4f; of which hi=inf (y is the middle of no old pair): %.4f, lo=-inf (no old-middle endpoint row): %.4f'
      % (q, unb.sum()*cell, (unb & np.isinf(z['hi'])).sum()*cell, (unb & np.isinf(z['lo'])).sum()*cell))
for qd in ['LL', 'UL', 'LR', 'UR']:
    m = unb & (quad == qd)
    if m.sum() == 0: continue
    g = gap[m]; lv = lev[m]
    print(' %s: area %.4f  level range %.3f-%.3f  window hi-lo: min %.3f  median %.3f  max %.3f  (positive: %d pts)'
          % (qd, m.sum()*cell, lv.min(), lv.max(), np.nanmin(g), np.nanmedian(g), np.nanmax(g), (g > 0).sum()))
    # level bands
    for lo_, hi_ in [(0, .5), (.5, 1.0), (1.0, 1.5), (1.5, 2.0)]:
        mm = m & (lev >= lo_) & (lev < hi_)
        if mm.sum(): print('     lev %.1f-%.1f: area %.4f, median gap %.3f' % (lo_, hi_, mm.sum()*cell, np.median(gap[mm])))
