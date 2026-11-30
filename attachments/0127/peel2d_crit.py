"""Height-free peeling test of grid samples of the 0098 planar tile (definitions from the .md; exact rational membership).
A finite set has a height (strict gain on distinct endpoints, equal heights on cousins) iff repeated removal of fully
exposed cousin classes empties it; a non-empty core in a sample is an obstruction for every height."""
import sys, itertools, time
from fractions import Fraction as F
import numpy as np
EPS, ETA, M = F(1, 10**6), F(1, 60000), F(7, 25)
def member_grid(q, phase):
    # critical-cut construction: c = 31/24, L = 5/12, h = 1/4, eps = 1e-9, eta = 1e-8, u = beta = 1e-5
    c = F(31, 24); L = 3 - 2 * c; h = F(1, 4); EPS = F(1, 10**9); ETA = F(1, 10**8); u = F(1, 10**5); beta = F(1, 10**5); C = L + u
    (nx, dx), (ny, dy) = [(p.numerator, p.denominator) for p in phase]
    X = [F(t * dx + nx, q * dx) for t in range(q)]; Y = [F(t * dy + ny, q * dy) for t in range(q)]
    S = np.zeros((q, q), dtype=bool)
    for ia in range(q):
        x = X[ia]
        for jb in range(q):
            y = Y[jb]; s = x + y
            old = s < c and ((x > F(1, 2) and F(2, 3) < s < F(7, 6)) or (x > F(1, 2) and y < F(1, 2) and s > F(7, 6) + EPS)
                             or (x < F(1, 2) and y > F(1, 2) and s > F(7, 6) + EPS and 2 * x + y > F(3, 2) + EPS))
            tx, ty = (1 if 2 * x >= 1 else 0), (1 if 2 * y >= 1 else 0)
            vx, vy = 2 * x - tx, 2 * y - ty; a, b = 1 - vx, 1 - vy; n = L - a - b
            new = False
            if a > 0 and b > 0 and ETA < n < h:
                if (tx, ty) in ((1, 0), (0, 1)): new = True
                elif (tx, ty) == (0, 0) and a < F(1, 3) and n > (1 + beta) * h * (C - a) / (C - a / 2): new = True
            S[ia, jb] = old or new
    return S
def peel(S):
    q = S.shape[0]; h = q // 2; idx2 = (2 * np.arange(q)) % q; cous = list(itertools.product([0, h], repeat=2))
    K = S.copy(); rounds = 0
    while K.any():
        Fk = np.fft.rfft2(K.astype(np.float64)); Cv = np.rint(np.fft.irfft2(Fk * Fk, s=K.shape)).astype(np.int64)
        nc = sum(np.roll(K, shift=c, axis=(0, 1)).astype(np.int64) for c in cous)
        r = np.where(K, Cv[np.ix_(idx2, idx2)] - nc, 0)
        notexp = K & (r != 0)
        bad = np.zeros_like(K)
        for c in cous: bad |= np.roll(notexp, shift=c, axis=(0, 1))
        rem = K & ~bad
        if not rem.any(): break
        K &= ~rem; rounds += 1
    return K, rounds
if __name__ == '__main__':
    q = int(sys.argv[1]); phases = [(F(1, 7), F(2, 11)), (F(5, 13), F(3, 17)), (F(1, 3) + F(1, 997), F(2, 3) + F(1, 991))]
    for ph in phases:
        t0 = time.time(); S = member_grid(q, ph)
        # how many sites of the zero-bit patch (both coordinates below 1/2)
        g = (np.arange(q) + float(ph[0])) / q; hgt = (np.arange(q) + float(ph[1])) / q
        patch = int((S & (g[:, None] < .5) & (hgt[None, :] < .5)).sum())
        K, rounds = peel(S)
        print('q=%d phase=(%s,%s): %d sites (density %.5f), %d in the new bottom-left patch; peeling %d rounds, core %d %s  [%.0fs]'
              % (q, ph[0], ph[1], int(S.sum()), S.sum() / q ** 2, patch, rounds, int(K.sum()), 'PEELS' if not K.any() else 'OBSTRUCTION', time.time() - t0))
        sys.stdout.flush()
