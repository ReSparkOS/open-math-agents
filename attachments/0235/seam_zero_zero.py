"""Completes the zero+zero class of my seam hole tests (wedge_check / rising_check / horizon_check used every 10th
zero slice on one side).  (1) one convex superset of the cropped zero sheet on both sides; (2) if that hits, all
pairs of the rigorous slices Z x Z (i <= j)."""
import sys
script = sys.argv[1]
exec(open(script).read().split('for cut in (True, False):')[0])
zs = [('zeroSup', to_phys(P, (0, 0))) for P in strip([(-1, 0, -CROP_A)])]
sup = hitsW(zs, zs)
print('%s: zero+zero with the cropped-sheet superset on both sides: %d hits %s' % (script, len(sup), sup[:3]), flush=True)
if sup:
    bad = []
    for i in range(len(Z)):
        bad += hitsW([Z[i]], Z[i:])
    print('%s: zero+zero over all %d x %d slice pairs (i <= j): %d hits %s' % (script, len(Z), len(Z), len(bad), bad[:3]), flush=True)
