"""Monte Carlo check of the row-survival probability in 0207: arcs [j/(2K), j/(2K)+h), h = 1/(4K), j in an optimal cap
C of [0,K); a fixed integer row (x-d, x, x+d) under x -> a x + b (a, b uniform on the circle) survives with probability
|C| h^2 / 2 = gamma/(8K), gamma = |C|/(4K), for every d != 0; surviving rows always lie in one arc."""
import numpy as np, itertools
def r3_cap(K):
    best = []
    def ok(S): return not any((x + z) % 2 == 0 and (x + z) // 2 in S for x, z in itertools.combinations(sorted(S), 2))
    def rec(i, S):
        nonlocal best
        if len(S) + (K - i) <= len(best): return
        if i == K:
            if len(S) > len(best): best = S[:]
            return
        if all(not ((i + z) % 2 == 0 and (i + z) // 2 in S) for z in S): rec(i + 1, S + [i])
        rec(i + 1, S)
    rec(0, []); assert ok(best); return best
rng = np.random.default_rng(7)
for K in (12, 20):
    C = np.array(r3_cap(K)); h = 1 / (4 * K); pred = len(C) * h * h / 2
    for d in (1, 2, 7, 13):
        n = 20_000_000; a = rng.random(n); b = rng.random(n); x = 5
        pts = [((a * (x + e * d) + b) % 1.0) for e in (-1, 0, 1)]
        lab = [np.floor(p * 2 * K) for p in pts]; inU = [(np.isin(l, C)) & ((p - l / (2 * K)) < h) for p, l in zip(pts, lab)]
        surv = inU[0] & inU[1] & inU[2]; same = (lab[0][surv] == lab[1][surv]) & (lab[1][surv] == lab[2][surv])
        print('K=%d |C|=%d d=%2d: survival %.3e (pred %.3e, ratio %.4f); site rate %.4f (gamma %.4f); surviving rows in one arc: %s'
              % (K, len(C), d, surv.mean(), pred, surv.mean() / pred, inU[1].mean(), len(C) * h, bool(same.all())), flush=True)
