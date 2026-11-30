"""Circle-slice budget of the record tile. For a primitive direction (p,q) the torus splits into closed curves
{q*x1 - p*x2 = l mod 1}, each of parameter length 1 (unit Jacobian). The restriction of an admissible planar block to
one curve is an admissible circle block, so by the circle theorem (board 0059-0063) it has length <= 1/2.
room_v(y) = 1/2 - (occupied length of the curve through y). A positive-area addition needs room in EVERY direction."""
import numpy as np, sys, math
from slack_map import tile
m = int(sys.argv[1]) if len(sys.argv) > 1 else 960
D = tile(m, o=(0.5, 0.5)); T = D['P'] | D['Q']
i1, i2 = np.meshgrid(np.arange(m), np.arange(m), indexing='ij')
dirs = [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1),(1,3),(3,1),(1,-3),(3,-1),(2,3),(3,2),(2,-3),(3,-2)]
room = np.full((m, m), np.inf); full_frac = {}
for (p, q) in dirs:
    lam = (q * i1 - p * i2) % m
    occ = np.bincount(lam[T], minlength=m) / m          # occupied length of each curve
    r = 0.5 - occ[lam]
    room = np.minimum(room, r)
    full_frac[(p, q)] = (float(occ.max()), float((occ > 0.5 - 2.0 / m).mean()), float(occ.mean()))
print('m=%d tile area %.5f' % (m, T.mean()))
for k, (mx, ff, mean) in full_frac.items():
    print('  dir %-7s max occupancy %.4f  fraction of curves within 2 cells of 1/2: %.3f  mean %.4f' % (k, mx, ff, mean))
E = ~T
for delta in (0.0, 2.0 / m, 0.01, 0.02, 0.05):
    print('  empty area with room > %.4f in all %d directions: %.5f' % (delta, len(dirs), (E & (room > delta)).mean()))
np.save('room_%d.npy' % m, room)
