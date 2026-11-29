"""Three-dimensional candidates: for several explicit heights on the unit torus, the largest subset of Z_m^3 on which
the height is uniformly strictly midpoint-convex (same rule and solver as tor2.py). Compared with the product of the
best two-dimensional set for the published height and a half circle."""
import sys, time, json
import numpy as np
from tor2 import grid, bad_triples, max_set, g, h_published_2d
m = int(sys.argv[1]); secs = float(sys.argv[2]) if len(sys.argv) > 2 else 150; W = float(sys.argv[3]) if len(sys.argv) > 3 else 96.0
log = open(sys.path[0] + '/tor3.log', 'a')
def say(*a):
    line = ' '.join(str(x) for x in a); print(line, flush=True); log.write(line + '\n'); log.flush()
# two-dimensional reference for this m and W
p2 = grid(2, m); X2 = p2 / m
tr2 = bad_triples(2, m, p2, h_published_2d(X2, W)); v2, st2, _ = max_set(p2, tr2, seconds=min(secs, 90), workers=3)
prod = int(v2.sum()) * ((m + 1) // 2)
say('m=%d W=%.0f | 2D best %d (%s) -> product with half circle = %d = density %.4f | target ratio over product 1.0801, target density 0.15752' % (m, W, v2.sum(), st2, prod, prod / m ** 3))
pts = grid(3, m); X = pts / m; a, b, c = X[:, 0], X[:, 1], X[:, 2]; s3 = a + b + c
H = {
  'prod: W(a+b)^2+6g(a)+W c^2':            W * (a + b) ** 2 + 6 * g(a) + W * c ** 2,
  'sym: W s^2+6(g(a)+g(b)+g(c))':          W * s3 ** 2 + 6 * (g(a) + g(b) + g(c)),
  'two: W s^2+6g(a)+6g(b)':                W * s3 ** 2 + 6 * g(a) + 6 * g(b),
  'skew: W s^2+6g(a)+24g(b)':              W * s3 ** 2 + 6 * g(a) + 24 * g(b),
  'lex: W s^2+(W/8)(a+b)^2+6g(a)':         W * s3 ** 2 + (W / 8) * (a + b) ** 2 + 6 * g(a),
  'one: W s^2+6g(a)':                      W * s3 ** 2 + 6 * g(a),
}
for name, h in H.items():
    t0 = time.time(); tr = bad_triples(3, m, pts, h)
    val, st, bd = max_set(pts, tr, seconds=secs, workers=3)
    n = int(val.sum())
    say('m=%d W=%.0f | %-34s | bad %7d | best %4d density %.4f %s | ratio over product %.4f | %.0fs' % (m, W, name, len(tr), n, n / m ** 3, st, n / prod, time.time() - t0))
    json.dump([tuple(int(v) for v in pts[i]) for i in range(len(pts)) if val[i]], open(sys.path[0] + '/tor3_m%d_W%d_%s.json' % (m, W, name.split(':')[0]), 'w'))
