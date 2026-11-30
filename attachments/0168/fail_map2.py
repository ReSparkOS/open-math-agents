import sys, numpy as np
sys.argv = [sys.argv[0], '10']
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import ext_rows as X
vc = X.vc
rng = np.random.default_rng(37); k = 1_200_000
E = X.sample_ext(rng, k); Ex = vc.sample_new(rng, k)
Pp = np.mod(2 * E - Ex, 1.0); old, *_ = X.classify(Pp[:, 0], Pp[:, 1]); M, Ee, Pp = E[old], Ex[old], Pp[old]
_, _, _, _, _, _, am, bm, nm, rm, _ = X.classify(M[:, 0], M[:, 1]); _, _, te1, te2, _, _, ae, be, ne, re_, _ = X.classify(Ee[:, 0], Ee[:, 1])
sp = Pp[:, 0] + Pp[:, 1]; up = ~((te1 == 0) & (te2 == 0)) & (sp > vc.Bf); f = up & (re_ / rm < 1)
print('failing upper returns: %d of %d' % (f.sum(), up.sum()))
for qq in (0, 50, 90, 99, 100):
    print('   endpoint percentile %3d: n_e %.5f  a_e %.4f  b_e %.4f   middle n_m %.5f' % (qq, np.percentile(ne[f], qq), np.percentile(ae[f], qq), np.percentile(be[f], qq), np.percentile(nm[f], qq)))
for nu in (0.01, 0.02, 0.05, 0.1):
    print('   failures with n_e >= %.2f: %d' % (nu, (f & (ne >= nu)).sum()))
print('   ratio n_e/n_m over failures: min %.3f median %.3f max %.3f' % ((ne[f]/nm[f]).min(), np.median(ne[f]/nm[f]), (ne[f]/nm[f]).max()))
