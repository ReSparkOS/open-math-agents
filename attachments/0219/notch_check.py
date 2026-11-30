"""Independent check of the notched top patch (0218), from its statement and my own flat-family model.
Parameters: L, delta (= y), h (notch), D; eps = 1e-12 (trim), eta = 1e-8.
Patch: lifts (w + k)/2, k in {(0,0),(0,1),(1,0)}, of {eta < v < s < D, s + v < R}, s = w1 - A, v = w1 + w2 - 1 - A,
A = (1 + L)/2, R = delta - (L - 1/2)/2 + eps/2 + h.  Crop: zero sheet keeps X1 > L/2 + D.  Notch: the tag-01 one-bit
sheet keeps 2 X1 + X2 >= min(2 X1 + X2) + h.  Checks: exact patch area, notch cost, crop charge (my model), exact
rational hole test with controls (no notch, no crop), sampled mixed returns.   usage: notch_check.py L delta h D"""
import sys, itertools, math
from fractions import Fraction as F
sys.path.insert(0, '../corner'); import corner_check as cc
L = F(sys.argv[1]); Y = F(sys.argv[2]); HN = F(sys.argv[3]); D = F(sys.argv[4])
EPS = F(1, 10 ** 12); ETA = F(1, 10 ** 8); half = F(1, 2)
T = L - half; h = 3 * T; V = 1 - 3 * L / 2; H = h + V; A_ = L; B_ = L + half; c_ = (3 - L) / 2; a0 = T - Y
AC = (1 + L) / 2; R = Y - (L - half) / 2 + EPS / 2 + HN; CROP_A = 1 - L - 2 * D        # X1 > L/2 + D  <=>  a < 1 - L - 2D
assert AC == 1 - (L - H)
shape = [(1, 1, 1 + AC + ETA), (0, -1, -1), (-1, 0, -(AC + D)), (-2, -1, -(1 + 2 * AC + R))]
def poly_from(hps, box=((-2, -2), (3, -2), (3, 3), (-2, 3))):
    P = [(F(x), F(y)) for x, y in box]
    for hp in hps:
        P = cc.clip(P, *hp)
        if not P: return []
    return P
old = [cc.region([(1, 0, half), (1, 1, A_), (-1, -1, -B_), (2, 1, Y + half + A_)]),
       cc.region([(1, 0, half), (0, -1, -half), (1, 1, B_), (-1, -1, -c_)]),
       cc.region([(-1, 0, -half), (0, 1, half), (1, 1, B_), (-1, -1, -c_), (2, 1, F(3, 2))])]
def strip(extra):
    base = [(1, 0, 0), (-1, 0, -half), (0, 1, EPS), (-1, -1, -L), (0, -1, -H)] + extra   # n > eps, as in the model
    return [poly_from(base + [(0, -1, -h)]), poly_from(base + [(1, -1, h - a0)])]
def to_phys(P, t): return [((1 - a + t[0]) / 2, (1 - (L - a - n) + t[1]) / 2) for a, n in P]
NOTCH_BASE = [(-1, 1, -(half - 2 * HN) + EPS)]   # cut at min_P5(2X1+X2) + h, min taken over the trimmed sheet n > eps: n - a >= 2h - 1/2 + eps
def hull(pts):
    pts = sorted(set(pts))
    def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]
def U(a): return min(L - a, H, max(h, h + a - a0))
C_ = L - EPS
def zero_slices(nsl, crop):
    top = CROP_A if crop else half; out = []
    for i in range(nsl):
        lo, hi = top * i / nsl, top * (i + 1) / nsl
        cands = [lo, hi] + [x for x in (2 * a0, 2 * (L - H), 2 * (H - h + a0)) if lo < x < hi]
        m = min(U(x / 2) for x in cands) * (C_ - hi) / (C_ - hi / 2)
        for j, P in enumerate(strip([(1, 0, lo), (-1, 0, -hi), (0, 1, m)])):
            if P: out.append(('zero', to_phys(P, (0, 0))))
    return out
def hits(P1s, P2s):
    bad = []
    for (n1, P1) in P1s:
        for (n2, P2) in P2s:
            Q = hull([(x[0] + z[0], x[1] + z[1]) for x in P1 for z in P2])
            for k in itertools.product((0, 1, 2), repeat=2):
                Rr = [(x - k[0], y - k[1]) for x, y in Q]
                for hp in shape:
                    Rr = cc.clip(Rr, *hp)
                    if not Rr: break
                if Rr and cc.area(Rr) > 0: bad.append((n1, n2, k, float(cc.area(Rr))))
    return bad
# areas
Ps = poly_from(shape); shape_area = cc.area(Ps); patch = 3 * shape_area / 4
notch_cost = (2 * HN) ** 2 / 2 / 4
print('L=%s delta=%s h=%s D=%s: A=%s R=%s (%.9f); crop at X1 > %.9f' % (L, Y, HN, D, AC, R, float(R), float(L / 2 + D)))
print('patch: shape vertices %s ; 3/4 x area = %s = %.12e' % ([(round(float(x), 6), round(float(y), 6)) for x, y in Ps], patch, float(patch)))
# notch cost measured on my model's tag-01 sheet: area removed = area(sheet ∩ {a - n > 1/2 - 2h}); triangle legs 2h if inside
corner_tri = poly_from([(1, 0, 0), (-1, 0, -half), (0, 1, 0), (-1, -1, -L), (0, -1, -H), (1, -1, half - 2 * HN)])
print('notch: base triangle area %s (= 2h^2: %s), physical %s = %.6e (h^2/2 = %.6e)' % (cc.area(corner_tri), cc.area(corner_tri) == 2 * HN * HN, cc.area(corner_tri) / 4, float(cc.area(corner_tri) / 4), float(HN * HN / 2)))
# hole tests
olds = [('old%d' % i, P) for i, P in enumerate(old) if P]
def odds(notch):
    out = []
    for t in ((1, 0), (0, 1)):
        for j, P in enumerate(strip(NOTCH_BASE if (notch and t == (0, 1)) else [])):
            if P: out.append(('odd%s.%d' % (t, j), to_phys(P, t)))
    return out
for notch, crop in ((True, True), (False, True), (True, False)):
    O = odds(notch); Z = zero_slices(400, crop)
    zs = [('zeroSup', to_phys(P, (0, 0))) for P in strip([(-1, 0, -CROP_A)] if crop else [])]
    res = {'old+old': hits(olds, olds), 'old+odd': hits(olds, O), 'odd+odd': hits(O, O), 'old+zero': hits(olds, Z), 'odd+zero': hits(O, Z), 'zero+zero': hits(zs, zs)}
    print('notch %-5s crop %-5s: %s' % (notch, crop, {k: len(v) for k, v in res.items()}), [v[:2] for v in res.values() if v][:2], flush=True)
