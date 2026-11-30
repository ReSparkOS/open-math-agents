"""Independent check of the seven reciprocal sectors in RetunedRidgeCurves.lean (0211): exact area F(r)-F(l) of each
region {l < x <= r, m x + b - g/(x+p) < y < u x + v} against its stated lower bound, and containment in the zero sheet of
my own flat-family model at L = 371/639, y = 18/391 (sampled points classified by flatL_check.classify)."""
import re, sys
from fractions import Fraction as F
from mpmath import mp, mpf, log
import numpy as np
mp.dps = 40
src = open(sys.argv[1]).read()
num = r'\(\s*(-?\d+)(?:/(\d+))?\s*\)'
cells = {}
for name, body in re.findall(r'def (c\d) : Cell := ⟨([^⟩]*)⟩', src):
    vals = [F(int(a), int(b) if b else 1) for a, b in re.findall(num, body)]
    assert len(vals) == 8, (name, body); cells[name] = vals
lows = [F(0)] + [F(int(a), int(b)) for a, b in re.findall(r'theorem mass[1-6] : ENNReal.ofReal \((\d+)/(\d+) : ℝ\)', src)]
sys.argv = ['flatL_check.py', '371/639', '18/391', 'none']
exec(open('flatL_check.py').read().split("if mode ==")[0].replace('E = 1e-7; XI = 2 * E', 'E = 1e-12; XI = 2 * E'))        # model definitions only (classify etc.)
rng = np.random.default_rng(3); tot = mpf(0); prev_r = None
for i in range(7):
    l, r, u, v, m, b, g, p = cells['c%d' % i]
    Fx = lambda x: (mpf(u.numerator) / u.denominator - mpf(m.numerator) / m.denominator) / 2 * x ** 2 + (mpf(v.numerator) / v.denominator - mpf(b.numerator) / b.denominator) * x + mpf(g.numerator) / g.denominator * log(x + mpf(p.numerator) / p.denominator)
    L_, R_ = mpf(l.numerator) / l.denominator, mpf(r.numerator) / r.denominator
    A = Fx(R_) - Fx(L_); tot += A
    xs = rng.uniform(float(l), float(r), 200000); lo = float(m) * xs + float(b) - float(g) / (xs + float(p)); hi = float(u) * xs + float(v)
    ok = hi > lo; ys = lo + rng.random(xs.size) * (hi - lo)
    old, new, t1, t2, *_ = classify(xs[ok], ys[ok])
    zero_frac = float(np.mean(new & (t1 == 0) & (t2 == 0))); old_frac = float(np.mean(old))
    print('c%d: x in (%.6f, %.6f], exact area %s, Lean lower %s, area >= lower: %s; sampled %d pts: zero-sheet %.6f, old %.6f%s'
          % (i, float(l), float(r), mp.nstr(A, 15), float(lows[i]), A >= mpf(lows[i].numerator) / lows[i].denominator, ok.sum(), zero_frac, old_frac,
             '' if prev_r is None else '; follows previous: %s' % (l >= prev_r)))
    prev_r = r
print('sum of exact sector areas %s ; my model zero sheet Z/4 = %.12f' % (mp.nstr(tot, 15), 0.025336946405 / 4))
