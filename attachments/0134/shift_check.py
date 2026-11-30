"""Independent checks of the shifted tile (board 0133), written from the definitions in Sliding-old-sum-boundaries.md.
(1) limiting area by direct numerical integration of the region (no use of the closed form);
(2) height-free peeling test of rational grid samples at small positive trims (a non-empty core rules out every height)."""
import sys, itertools, time, math
from fractions import Fraction as F
import numpy as np

T = F(-1, 64)
A0, B0, c0 = F(2, 3) + T, F(7, 6) + T, F(31, 24) + T
L0 = 3 - 2 * c0; h0 = F(1, 4); d0 = L0 - h0

def member(x, y, eps, eta, u, beta):
    """membership of the physical point (x,y) in the tile with trims eps (old gap), eta (strip floor), u, beta (zero patch margins)"""
    s = x + y; half = F(1, 2) if isinstance(x, F) else 0.5
    old = s < c0 and ((x > half and A0 < s < B0) or (x > half and y < half and s > B0 + eps)
                      or (x < half and y > half and s > B0 + eps and s + x > F(3, 2) + eps))
    tx, ty = (1 if 2 * x >= 1 else 0), (1 if 2 * y >= 1 else 0)
    vx, vy = 2 * x - tx, 2 * y - ty
    a, b = 1 - vx, 1 - vy; n = L0 - a - b; C = L0 + u
    new = False
    if 0 < vx < 1 and 0 < vy < 1 and a > 0 and b > 0 and eta < n < h0:
        if (tx, ty) in ((1, 0), (0, 1)): new = True
        elif (tx, ty) == (0, 0) and a < 2 * d0 and n * (C - a / 2) > (1 + beta) * h0 * (C - a): new = True
    return old, new

def area_limit(m=4000):
    """midpoint-rule area of the zero-trim footprint, split into old, one-bit and zero-tag parts, on an m x m grid of cells,
    plus an exact 1-D integral for the zero-tag sheet from its defining inequality."""
    xs = (np.arange(m) + 0.5) / m; X, Y = np.meshgrid(xs, xs, indexing='ij'); S = X + Y
    cf, Af, Bf = float(c0), float(A0), float(B0)
    old = (S < cf) & (((X > .5) & (S > Af) & (S < Bf)) | ((X > .5) & (Y < .5) & (S > Bf)) | ((X < .5) & (Y > .5) & (S > Bf) & (S + X > 1.5)))
    tx = (2 * X >= 1).astype(int); ty = (2 * Y >= 1).astype(int); vx = 2 * X - tx; vy = 2 * Y - ty
    a = 1 - vx; b = 1 - vy; L = float(L0); h = float(h0); n = L - a - b
    strip = (a > 0) & (b > 0) & (n > 0) & (n < h)
    one = strip & (((tx == 1) & (ty == 0)) | ((tx == 0) & (ty == 1)))
    zero = strip & (tx == 0) & (ty == 0) & (a < 2 * float(d0)) & (n * (L - a / 2) > h * (L - a))
    both = old & (one | zero)
    return old.mean(), one.mean(), zero.mean(), int(both.sum())

def sheet_integral(steps=2_000_000):
    """physical zero-tag sheet area = (1/4) * integral over a in (0, 2d) of the length of b with
    h(L-a)/(L-a/2) < n < min(h, L-a), n = L - a - b, b > 0 (written out directly from the defining inequality)."""
    L, h, d = float(L0), float(h0), float(d0); tot = 0.0; da = 2 * d / steps
    for i in range(steps):
        a = (i + 0.5) * da
        nlo = h * (L - a) / (L - a / 2); nhi = min(h, L - a)
        if nhi > nlo: tot += (nhi - nlo) * da          # length in n equals length in b at fixed a
    return tot / 4

def member_grid(q, phase, eps, eta, u, beta):
    (nx, dx), (ny, dy) = [(p.numerator, p.denominator) for p in phase]
    X = [F(t * dx + nx, q * dx) for t in range(q)]; Y = [F(t * dy + ny, q * dy) for t in range(q)]
    Sg = np.zeros((q, q), dtype=bool)
    for i in range(q):
        for j in range(q):
            o, nw = member(X[i], Y[j], eps, eta, u, beta)
            Sg[i, j] = o or nw
    return Sg

def peel(Sg):
    q = Sg.shape[0]; hq = q // 2; idx2 = (2 * np.arange(q)) % q; cous = list(itertools.product([0, hq], repeat=2))
    K = Sg.copy(); rounds = 0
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
    mode = sys.argv[1]
    if mode == 'area':
        closed = 4823 / 18432 + (43 / 768) * math.log(43 / 24)
        si = sheet_integral()
        print('L=%s h=%s d=%s A=%s B=%s c=%s' % (L0, h0, d0, A0, B0, c0))
        print('sheet integral from the defining inequality: %.12f ; closed form (43/768)ln(43/24)+... check below' % si)
        o, one, z, both = area_limit(int(sys.argv[2]) if len(sys.argv) > 2 else 4000)
        print('grid midpoint areas: old %.6f  one-bit %.6f  zero %.6f  total %.6f  (old/new overlaps counted: %d cells)' % (o, one, z, o + one + z, both))
        base = 4823 / 18432 + (43 / 768) * math.log(43 / 24) - si
        print('closed-form theta = %.12f ; implied old+one-bit area = theta - sheet = %.12f' % (closed, base))
        print('coefficient 2*sqrt(log2(1/theta)) = %.13f' % (2 * math.sqrt(math.log2(1 / closed))))
    else:
        q = int(sys.argv[2]); tr = F(1, 10**6)
        phases = [(F(1, 7), F(2, 11)), (F(5, 13), F(3, 17)), (F(1, 3) + F(1, 997), F(2, 3) + F(1, 991))]
        for ph in phases:
            t0 = time.time(); Sg = member_grid(q, ph, tr, tr, tr, tr)
            g = (np.arange(q) + float(ph[0])) / q; hgt = (np.arange(q) + float(ph[1])) / q
            patch = int((Sg & (g[:, None] < .5) & (hgt[None, :] < .5)).sum())
            K, rounds = peel(Sg)
            print('q=%d phase=(%s,%s): %d sites (density %.5f), %d zero-tag sites; peeling %d rounds, core %d %s [%.0fs]'
                  % (q, ph[0], ph[1], int(Sg.sum()), Sg.sum() / q ** 2, patch, rounds, int(K.sum()), 'PEELS' if not K.any() else 'OBSTRUCTION', time.time() - t0))
            sys.stdout.flush()
