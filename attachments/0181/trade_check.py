"""Independent check of ChatGPT's lower-corner trade (board 0179, Lower-corner-trade.md), written from the stated formulas:
three-support tile; v = 1/64, u = v * min_i g_i = 47963977/3198128704; the LOWER old polygon keeps x1 > 1/2+u OR s > A+v
(the corner 1/2 < x1 <= 1/2+u, A < s <= A+v is removed, area u v); all three shoulder intercepts b_i -> b_i - u, used in the
shoulder edge, the lower guard and the zero roof; walls, A, B, c, h, H and the pole C0 = L - 1/98 unchanged.
modes: area | rows seed k | peel q... """
import sys, math, time
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '../corner'); sys.path.insert(0, '../three'); sys.path.insert(0, '../slant')
import corner_check as cc
import three_check as tc

V = F(1, 64); G = [g for b, g in tc.SL]; U = V * min(G)
assert U == F(47963977, 3198128704)
SL_new = [(b - U, g) for b, g in tc.SL]
tc.SLf = [(float(b), float(g)) for b, g in SL_new]          # shifted intercepts everywhere (edge, guard, roof)
Uf, Vf = float(U), float(V)
_classify = tc.classify
def classify(X1, X2):
    out = list(_classify(X1, X2))
    s = X1 + X2
    corner = (X1 > .5) & (X1 <= .5 + Uf) & (s > tc.Af) & (s <= tc.Af + Vf)
    out[0] = out[0] & ~corner
    return tuple(out)
tc.classify = classify                                         # the row/peel samplers in tc call tc.classify

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'area':
        old = F(9935, 45864) - U * V
        print('u =', U, '= %.10f ; corner area uv = %.3e ; old area %.12f' % (float(U), float(U * V), float(old)))
        print('piece self-test %.1e' % tc.piece_selftest(np.random.default_rng(2)))
        for m in (1_000_000, 4_000_000):
            S, Z = tc.new_area(m); tot = float(old) + (2 * S + Z) / 4
            print('n-grid %d: S %.12f Z %.12f AREA %.11f coefficient %.9f' % (m, S, Z, tot, 2 * math.sqrt(math.log2(1 / tot))))
        print('claimed limiting area in [0.296594053371, 0.296594053372]; three-support baseline 0.2962743334')
    elif mode == 'rows':
        rng = np.random.default_rng(int(sys.argv[2])); k = int(float(sys.argv[3])); t0 = time.time()
        for b, eb in ((None, None), ('K', None), ('edge', None), ('shoulder', None), (None, 'zero-edge'), ('zero-edge', 'zero-edge'), ('shoulder', 'shoulder')):
            print('mixed returns, middles %-9s endpoints %-9s:' % (b or 'uniform', eb or 'uniform'), tc.mixed(rng, k, b, eb)); sys.stdout.flush()
        print('new middle between two old points: %d' % tc.two_old(rng, k))
        print('new-new-new: %d violations, %d base-midpoint rows' % tc.three_new(rng, k))
        for eps in (1e-2, 1e-3):
            rows, worst = tc.old_rows(rng, k, eps)
            print('old rows at eps=%g: %d rows, minimum slack %.4g%s' % (eps, rows, worst, '' if worst >= 0 else '  VIOLATION'))
        print('[%.0fs]' % (time.time() - t0))
    elif mode == 'peel':
        for q in map(int, sys.argv[2:]):
            for ph in [(1 / 7, 2 / 11), (5 / 13, 3 / 17), (1 / 3 + 1 / 997, 2 / 3 + 1 / 991)]:
                i = np.arange(q); X1, X2 = np.meshgrid((i + ph[0]) / q, (i + ph[1]) / q, indexing='ij')
                old, new, *_ = classify(X1, X2); Sg = old | new; t0 = time.time(); Kc, rounds = cc.peel(Sg)
                print('q=%d phase=(%.4f,%.4f): %d sites (density %.5f); %d rounds, core %d %s [%.0fs]' %
                      (q, ph[0], ph[1], int(Sg.sum()), Sg.mean(), rounds, int(Kc.sum()), 'PEELS' if not Kc.any() else 'OBSTRUCTION', time.time() - t0)); sys.stdout.flush()
