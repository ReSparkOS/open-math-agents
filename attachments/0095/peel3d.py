"""Height-free admissibility test of a 3D tile on a fine grid (necessary condition, rigorous for obstructions).

A finite set K in the torus has a height (h(x)+h(z)-2h(y) > 0 on rows with distinct endpoints, >= 0 when the
endpoints coincide, i.e. equal heights on half-period cousins) iff it can be peeled: repeatedly remove a whole
cousin class all of whose members are exposed (not the middle of a row with distinct endpoints in the current set).
Any sample of the open tile is a finite subset of it, so a non-empty core of a sample is an obstruction for every
height on the tile.  Rows of the phase-shifted grid ((i + phi)/q) are exactly the index rows i + k = 2j (mod q).

Exposure counts by FFT: r(m) = #{ordered (x, z) in K^2 : x + z = 2m, x != z} = (K*K)(2m) - #{cousins of m in K}.

usage: peel3d.py tile.json q [--delete3]        --delete3: first delete q in S with q + d, q + 2d in S for some
                                                 d = (+-1/3, +-1/3, +-1/3) and x(q) < 1/3 (breaks every 3-cycle)
"""
import sys, json, itertools, time
from fractions import Fraction as F
from math import lcm
import numpy as np

def grid_membership(tile, q, phase):
    dens = [p.denominator for p in phase]; D = dens[0] * dens[1] * dens[2]
    ax = [np.array([(i * dens[k] + phase[k].numerator) * (D // dens[k]) for i in range(q)], dtype=np.int64) for k in range(3)]
    Y = np.meshgrid(*ax, indexing='ij')                  # x_k = Y_k / (q D)
    inside = np.zeros((q, q, q), dtype=bool); ties = 0
    for piece in tile['pieces']:
        m = np.ones((q, q, q), dtype=bool)
        for c in piece['planes']:
            n = [F(v) for v in c[:3]]; b = F(c[3]); L = lcm(*[v.denominator for v in n + [b]])
            lhs = sum(int(n[k] * L) * Y[k] for k in range(3)); rhs = int(b * L) * q * D
            ties += int(np.count_nonzero(m & (lhs == rhs)))
            m &= lhs > rhs
        for k in range(3):                               # cube walls 0 < x_k < 1 (automatic on the grid)
            pass
        inside |= m
    return inside, ties

def peel(S, q, verbose=True):
    assert q % 2 == 0
    h = q // 2; idx2 = (2 * np.arange(q)) % q
    cous = list(itertools.product([0, h], repeat=3))
    K = S.copy(); rounds = 0; t0 = time.time(); removed_per_round = []
    while K.any():
        Kf = K.astype(np.float64)
        Fk = np.fft.rfftn(Kf)
        C = np.rint(np.fft.irfftn(Fk * Fk, s=K.shape, axes=(0, 1, 2))).astype(np.int64)
        C2 = C[np.ix_(idx2, idx2, idx2)]
        nc = sum(np.roll(K, shift=c, axis=(0, 1, 2)).astype(np.int64) for c in cous)
        r = np.where(K, C2 - nc, 0)
        exposed = K & (r == 0)
        notexp = K & ~exposed
        classbad = np.zeros_like(K)
        for c in cous: classbad |= np.roll(notexp, shift=c, axis=(0, 1, 2))
        rem = K & ~classbad
        nrem = int(rem.sum())
        if nrem == 0: break
        K &= ~rem; rounds += 1; removed_per_round.append(nrem)
        if verbose and rounds % 25 == 0:
            print('   round %d: removed %d, left %d (%.0fs)' % (rounds, nrem, int(K.sum()), time.time() - t0)); sys.stdout.flush()
    return K, rounds, removed_per_round

def witnesses(K, q, m, limit=6):
    """rows with distinct endpoints in K whose middle is m: half-difference vectors v = x - m (centred)"""
    pts = np.argwhere(K); out = []
    for x in pts:
        z = (2 * m - x) % q
        if (z == x).all() or not K[tuple(z)]: continue
        v = ((x - m + q // 2) % q) - q // 2
        out.append(tuple(int(t) for t in v))
        if len(out) >= limit: break
    return out

if __name__ == '__main__':
    tile = json.load(open(sys.argv[1])); q = int(sys.argv[2])
    phase = [F(1, 7), F(2, 11), F(3, 13)]
    S, ties = grid_membership(tile, q, phase)
    n0 = int(S.sum())
    print('%s at q=%d (phase %s): %d sample points, density %.5f, boundary ties %d'
          % (sys.argv[1], q, [str(p) for p in phase], n0, n0 / q ** 3, ties)); sys.stdout.flush()
    if '--delete3' in sys.argv:
        assert q % 3 == 0
        t = q // 3; dele = np.zeros_like(S)
        xlt = (np.arange(q) < t)[:, None, None]          # x-index < q/3  <=>  x = (i + phi)/q < 1/3
        for sg in itertools.product([1, -1], repeat=3):
            d = tuple(s * t for s in sg)
            A = np.roll(S, shift=tuple(-v for v in d), axis=(0, 1, 2))          # A[p] = S[p + d]
            B = np.roll(S, shift=tuple(-2 * v for v in d), axis=(0, 1, 2))      # B[p] = S[p + 2d]
            dele |= S & A & B & xlt
        nd = int(dele.sum()); S &= ~dele
        print('  3-cycle deletion (x < 1/3): removed %d = %.3f%% of the sample; %d left (density %.5f)'
              % (nd, 100 * nd / n0, int(S.sum()), S.sum() / q ** 3)); sys.stdout.flush()
    K, rounds, rpr = peel(S, q)
    nk = int(K.sum())
    print('  peeling: %d rounds, core size %d %s' % (rounds, nk, '(PEELS COMPLETELY: the sample has a height)' if nk == 0 else '(OBSTRUCTION for every height)'))
    if nk:
        pts = np.argwhere(K)
        print('  core: x-index range %d..%d, y %d..%d, z %d..%d' % (pts[:, 0].min(), pts[:, 0].max(), pts[:, 1].min(), pts[:, 1].max(), pts[:, 2].min(), pts[:, 2].max()))
        from collections import Counter
        cnt = Counter()
        rng = np.random.default_rng(1)
        for i in rng.choice(len(pts), size=min(200, len(pts)), replace=False):
            for v in witnesses(K, q, pts[i], limit=4):
                vv = tuple(sorted([v, tuple(-t for t in v)])[0])
                cnt[vv] += 1
        print('  most common half-difference vectors (x - m, in grid steps of 1/%d) among sampled core rows:' % q)
        for v, c in cnt.most_common(12): print('     ', v, c)
        np.save(sys.argv[1].replace('.json', '_core_q%d.npy' % q), pts)
