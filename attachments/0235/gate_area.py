"""0232 curved third lift: exact area of my own 16-slab underfill (rational polygons) and of the full curved region
(mpmath), on top of my horizon-seam model (same W, cut, first layer)."""
exec(open('horizon_check.py').read().split('# exact hole test')[0])
from mpmath import mp, mpf, quad, findroot
P_ = F(17, 100); RHO = F(10009, 10000); lW = 2 * bW - 1; sW = F(4043129980003591, 6441000000000000)
g = lambda X: (X - P_) / ((1 + X) / 2 - P_)
U = F(0)
xs = [F(1, 2) + k * (lW - F(1, 2)) / 16 for k in range(17)]
for k in range(16):
    gk = g(xs[k + 1])
    P = poly_from(Wh + [(1, 0, xs[k]), (-1, 0, -xs[k + 1]), (1, 1, sW), (RHO * gk, 1, RHO * gk * lW)])
    if P: U += cc.area(P)
Pl = poly_from(Wh + [(1, 0, lW), (1, 1, sW)]); U += cc.area(Pl) if Pl else 0
layer1_mine = mpf('0.296534134133') - mpf('4.351378988e-4') - mpf(55965361) / 72200000000 + mpf(22109842006938142919998917) / 23104000000000000000000000000
mp.dps = 30
b_, c_, t_, l_, s_, p_, r_, eta_ = [mpf(x.numerator) / x.denominator for x in (bW, cW, tW, lW, sW, P_, RHO, ETAw)]
top = lambda X: min(t_ * (1 + X - 2 * c_), 2 * b_ - 2 * X)
low = lambda X: max(eta_, s_ - X, r_ * (l_ - X) * (X - p_) / ((1 + X) / 2 - p_) if X < l_ else eta_)
f = lambda X: max(mpf(0), top(X) - low(X))
pts = [mpf(1) / 2, l_, b_, (2 * b_ + t_ * (2 * c_ - 1)) / (2 + t_)]
for guess in (0.55, 0.6, 0.62, 0.65):
    for fn in (lambda X: (s_ - X) - r_ * (l_ - X) * (X - p_) / ((1 + X) / 2 - p_), lambda X: top(X) - (s_ - X), lambda X: top(X) - r_ * (l_ - X) * (X - p_) / ((1 + X) / 2 - p_)):
        try:
            z = findroot(fn, guess)
            if mpf(1) / 2 < z < b_: pts.append(z)
        except Exception: pass
pts = sorted(set([mp.nstr(z, 25) for z in pts])); pts = [mpf(z) for z in pts]
fine = []
for i in range(len(pts) - 1):
    for j in range(64): fine.append(pts[i] + (pts[i + 1] - pts[i]) * j / 64)
fine.append(pts[-1])
Acurved = sum(quad(f, [fine[i], fine[i + 1]]) for i in range(len(fine) - 1))
Wa = cc.area(Wp)
for name, A01 in (('16-slab underfill (mine)', mpf(U.numerator) / U.denominator), ('full curved region', Acurved), ('former rule Y > 0.741(l-X)', mpf(cc.area(W01).numerator) / cc.area(W01).denominator)):
    tot = layer1_mine + (2 * mpf(Wa.numerator) / Wa.denominator + A01) / 4 - mpf(cut_cost.numerator) / cut_cost.denominator
    print('%-28s base area of the 01 region %.12e ; my total area %.13f' % (name, float(A01), float(tot)))
print('stated floor 0.2989257505675837 (underfill); curved minus underfill, physical: %.9e (ChatGPT bracket 4.683227e-6 .. 5.286475e-6)' % float((Acurved - mpf(U.numerator) / U.denominator) / 4))
print('slab ends:', [round(float(x), 6) for x in xs[:3]], '...', round(float(lW), 9), ' s =', float(sW))
