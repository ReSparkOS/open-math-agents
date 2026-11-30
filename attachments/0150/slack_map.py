"""Leading-order slack map of the shifted record tile (paper Section 3, t = -1/64), written from the paper's definitions.

Heights at leading order (trims -> 0, k -> infinity):
  old points x in P : H = W * lev(x)^2 with W = 24/eps^2 huge          ('old tier')
  new points in Q   : H = A + Gamma*J(w) + ..., A = 2M+3 above every old height ('new tier');
                      J-comparisons reduce to comparisons of the score rho = n/(C-a) as k -> infinity.
A candidate point y outside T can be inserted, keeping every existing height, in one of three tiers:
  old tier : y is never an endpoint of a row whose middle is new (unless the other endpoint is new with a
             strictly larger score), and lo(y) < hi(y), where
             hi(y) = min over distinct old x,z with x+z = 2y of (lev(x)^2+lev(z)^2)/2,
             lo(y) = max over old q (middle), old r with y+r = 2q of 2 lev(q)^2 - lev(r)^2;
  mid tier : (above all old, below all new) y is the middle of no distinct old pair (2y outside P+P), and the
             same new-middle endpoint condition as the old tier;
  new tier : 2y outside P+P, and a score window lo_rho < hi_rho from rows with new points.
All rows are torus rows on an even grid of side q (indices: i_x + i_z = 2 i_y mod q), so half-period cousins count.
This is a necessary-condition screen for single-point insertion; regions must persist under refinement."""
import sys, time, json
import numpy as np

t = -1.0 / 64
Al, Bl, cl = 2 / 3 + t, 7 / 6 + t, 31 / 24 + t
L = 3 - 2 * cl; h = 0.25; d = L - h
EPS = ETA = U = TAU = 1e-6
C = L + U

def tile(q, o=(0.1372, 0.2713)):
    i = np.arange(q)
    X1, X2 = np.meshgrid((i + o[0]) / q, (i + o[1]) / q, indexing='ij')
    lev = X1 + X2
    Plow = (X1 > .5) & (lev > Al) & (lev < Bl)
    Pright = (X1 > .5) & (X2 < .5) & (lev > Bl + EPS) & (lev < cl)
    Pleft = (X1 < .5) & (X2 > .5) & (lev > Bl + EPS) & (2 * X1 + X2 > 1.5 + EPS) & (lev < cl)
    P = Plow | Pright | Pleft
    t1 = (2 * X1 >= 1).astype(int); t2 = (2 * X2 >= 1).astype(int)
    w1 = 2 * X1 - t1; w2 = 2 * X2 - t2
    a = 1 - w1; b = 1 - w2; n = w1 + w2 - (2 * cl - 1)
    strip = (w1 > 0) & (w1 < 1) & (w2 > 0) & (w2 < 1) & (n > ETA) & (n < h)
    Z = strip & ((1 + TAU) * h * (C - a) < n * (C - a / 2))
    Q10 = strip & (t1 == 1) & (t2 == 0); Q01 = strip & (t1 == 0) & (t2 == 1); Q00 = Z & (t1 == 0) & (t2 == 0)
    Q = Q10 | Q01 | Q00
    assert not (P & Q).any()
    rho = np.where(Q, n / (C - a), np.nan)
    # hole bases: base w of every grid point (for reporting where new-tier candidates sit)
    return dict(X1=X1, X2=X2, lev=lev, P=P, Q=Q, Q10=Q10, Q01=Q01, Q00=Q00, rho=rho, t1=t1, t2=t2,
                n=n, a=a, b=b, strip=strip)

def fft_conv(f, g):
    return np.rint(np.fft.irfft2(np.fft.rfft2(f) * np.fft.rfft2(g), s=f.shape)).astype(np.int64)

def fft_corr(f, g):  # corr(d) = sum_s f(s) g(s-d)
    return np.rint(np.real(np.fft.ifft2(np.fft.fft2(f) * np.conj(np.fft.fft2(g))))).astype(np.int64)

def double_count(S):
    """N2S(s) = #{u in S : 2u = s mod q}"""
    q = S.shape[0]; out = np.zeros(S.shape, np.int64)
    u1, u2 = np.nonzero(S)
    np.add.at(out, ((2 * u1) % q, (2 * u2) % q), 1)
    return out

def cousin_count(S):
    q = S.shape[0]; hq = q // 2
    return sum(np.roll(S, shift=(b1 * hq, b2 * hq), axis=(0, 1)).astype(np.int64) for b1 in (0, 1) for b2 in (0, 1))

def middles(j1, j2, r1, r2, q):
    """for candidates j (arrays, shape (m,1)) and partners r (shape (1,k)): the 4 middles u with 2u = j+r mod q,
    valid only where j+r is even in both coordinates. Returns list of (u1,u2) arrays and the validity mask."""
    s1 = (j1 + r1) % q; s2 = (j2 + r2) % q
    ok = (s1 % 2 == 0) & (s2 % 2 == 0)
    hq = q // 2; outs = []
    for b1 in (0, 1):
        for b2 in (0, 1):
            outs.append(((s1 // 2 + b1 * hq) % q, (s2 // 2 + b2 * hq) % q))
    return outs, ok

def run(q, chunk=192):
    t0 = time.time(); D = tile(q)
    P, Q, lev, rho = D['P'], D['Q'], D['lev'], D['rho']
    T = P | Q; empty = ~T
    Pf = P.astype(np.float64)
    # (A) old-sumset hole: y is the middle of no distinct-endpoint old pair
    CPP = fft_conv(Pf, Pf)
    two = (2 * np.arange(q)) % q
    Mold = CPP[np.ix_(two, two)] - cousin_count(P)
    hole = Mold == 0
    # (B) y is an endpoint of a row (y, q' in Q, r in P)
    EQP = fft_corr(double_count(Q).astype(np.float64), Pf)
    blockedQP = EQP > 0
    cand = np.argwhere(empty)
    pidx = np.argwhere(P); qidx = np.argwhere(Q)
    lev2 = lev ** 2
    res = {k: np.full(len(cand), np.nan) for k in ('hi', 'lo', 'qqblock', 'lo_rho', 'hi_rho')}
    for s in range(0, len(cand), chunk):
        cj = cand[s:s + chunk]; j1 = cj[:, 0:1]; j2 = cj[:, 1:2]
        # hi(y): distinct old x,z with x+z = 2y
        x1 = pidx[None, :, 0]; x2 = pidx[None, :, 1]
        z1 = (2 * j1 - x1) % q; z2 = (2 * j2 - x2) % q
        okz = P[z1, z2] & ~((z1 == x1) & (z2 == x2))
        val = np.where(okz, (lev2[x1, x2] + lev2[z1, z2]) / 2, np.inf)
        res['hi'][s:s + chunk] = val.min(axis=1)
        # lo(y): old middle u, old r with y + r = 2u
        outs, ok = middles(j1, j2, x1, x2, q)
        lo = np.full(ok.shape, -np.inf)
        for (u1, u2) in outs:
            m = ok & P[u1, u2]
            lo = np.maximum(lo, np.where(m, 2 * lev2[u1, u2] - lev2[x1, x2], -np.inf))
        res['lo'][s:s + chunk] = lo.max(axis=1)
        # (B') rows (y, q' in Q, r in Q) with rho(r) <= rho(q') also block the old and mid tiers
        r1 = qidx[None, :, 0]; r2 = qidx[None, :, 1]
        outs, ok = middles(j1, j2, r1, r2, q)
        blk = np.zeros(ok.shape, bool); lor = np.full(ok.shape, -np.inf)
        for (u1, u2) in outs:
            m = ok & Q[u1, u2]
            ru = rho[u1, u2]; rr = rho[r1, r2]
            blk |= m & (rr <= ru)
            lor = np.maximum(lor, np.where(m & (rr <= ru), ru, -np.inf))      # (N7)
        res['qqblock'][s:s + chunk] = blk.any(axis=1)
        # (N6): new middle q', old r  -> rho_y > rho(q')
        outs, ok = middles(j1, j2, x1, x2, q)
        lo6 = np.full(ok.shape, -np.inf)
        for (u1, u2) in outs:
            m = ok & Q[u1, u2]
            lo6 = np.maximum(lo6, np.where(m, rho[u1, u2], -np.inf))
        res['lo_rho'][s:s + chunk] = np.maximum(lor.max(axis=1), lo6.max(axis=1))
        # (N2): old x, new z with x+z = 2y -> rho_y < rho(z);  (N3): new x, new z -> rho_y < max(rho_x, rho_z)
        z1 = (2 * j1 - x1) % q; z2 = (2 * j2 - x2) % q
        hi2 = np.where(Q[z1, z2], rho[z1, z2], np.inf).min(axis=1)
        zz1 = (2 * j1 - r1) % q; zz2 = (2 * j2 - r2) % q
        m3 = Q[zz1, zz2] & ~((zz1 == r1) & (zz2 == r2))
        hi3 = np.where(m3, np.fmax(rho[r1, r2], rho[zz1, zz2]), np.inf).min(axis=1)
        res['hi_rho'][s:s + chunk] = np.minimum(hi2, hi3)
    c1, c2 = cand[:, 0], cand[:, 1]
    hole_c = hole[c1, c2]; bQP = blockedQP[c1, c2]; bQQ = res['qqblock'].astype(bool)
    unblocked = ~bQP & ~bQQ
    old_ok = unblocked & (res['lo'] < res['hi'])
    mid_ok = unblocked & hole_c
    new_ok = hole_c & (res['lo_rho'] < res['hi_rho'])
    any_ok = old_ok | mid_ok | new_ok
    cell = 1.0 / q ** 2
    X1, X2 = D['X1'][c1, c2], D['X2'][c1, c2]
    quad = (X1 >= .5).astype(int) * 2 + (X2 >= .5).astype(int)   # 0: (0,0) LL, 1: (0,1) UL, 2: (1,0) LR, 3: (1,1) UR
    summ = dict(q=q, tile_area=float(T.mean()), P_area=float(P.mean()), Q_area=float(Q.mean()),
                hole_area_all=float(hole.mean()), hole_empty=float(hole_c.sum() * cell),
                unblocked_empty=float(unblocked.sum() * cell),
                old_ok=float(old_ok.sum() * cell), mid_ok=float(mid_ok.sum() * cell), new_ok=float(new_ok.sum() * cell),
                any_ok=float(any_ok.sum() * cell),
                any_ok_by_quadrant={nm: float((any_ok & (quad == k)).sum() * cell) for k, nm in enumerate(['LL', 'UL', 'LR', 'UR'])},
                secs=round(time.time() - t0, 1))
    np.savez_compressed('slack_q%d.npz' % q, cand=cand, hole=hole_c, bQP=bQP, bQQ=bQQ, lo=res['lo'], hi=res['hi'],
                        lo_rho=res['lo_rho'], hi_rho=res['hi_rho'], old_ok=old_ok, mid_ok=mid_ok, new_ok=new_ok,
                        P=P, Q=Q)
    return summ

if __name__ == '__main__':
    for q in map(int, sys.argv[1:]):
        print(json.dumps(run(q))); sys.stdout.flush()
