"""G7: exact checks of the numbers in Theorem 1.4 and Remarks 8.1-8.3.
Run: python3 g7_numbers.py  (needs mpmath, sympy)"""
from fractions import Fraction as F
from math import isqrt
import mpmath as mp
from sympy import primerange
mp.mp.dps = 40
thW = F(2989257505675837, 10**16)          # HorizonGateMass.areaFloor
E = F(7, 24)
def ceil(q): return -((-q.numerator)//q.denominator)
out = []
print("sqrt(theta_W) =", mp.sqrt(mp.mpf(thW.numerator)/thW.denominator))
th1 = mp.mpf(4823)/18432 + mp.mpf(43)/768*mp.log(mp.mpf(43)/24)
print("theta_1 =", th1, " sqrt(theta_1) =", mp.sqrt(th1))
print("sqrt(7/24) =", mp.sqrt(mp.mpf(7)/24))
print("2 sqrt(log2(1/theta_W)) =", 2*mp.sqrt(mp.log(1/(mp.mpf(thW.numerator)/thW.denominator), 2)))
# EG upper-bound constant J(p): r3(F_p^n) <= (J(p) p)^n, J(p) = min_{0<t<1} (1-t^p)/((1-t) t^((p-1)/3)) / p
def J(p):
    f = lambda t: (1-t**p)/((1-t)*t**(mp.mpf(p-1)/3))/p
    lo, hi = mp.mpf('1e-9'), 1 - mp.mpf('1e-9')   # f is unimodal on (0,1): ternary search
    for _ in range(200):
        a, c = lo + (hi-lo)/3, hi - (hi-lo)/3
        if f(a) < f(c): hi = c
        else: lo = a
    return f((lo+hi)/2)
bad_ceil = []; bad_root = []; bad_ehps = []; bad_eg = []
P = list(primerange(3, 20000))
for p in P:
    b = ceil(p*p*thW); be = ceil(p*p*E)
    if not (F(b-1, p*p) < thW <= F(b, p*p) and b <= p*p): bad_ceil.append(p)
    if not (F(b, p*p) >= thW): bad_root.append(p)          # sqrt(b)/p >= sqrt(theta_W)
    if (b > be) != (p >= 11): bad_ehps.append(p)
for p in P[:100]:
    b = ceil(p*p*thW)
    if not mp.sqrt(b)/p < J(p): bad_eg.append(p)
print("odd primes checked:", len(P), "up to", P[-1])
print("b-1 < p^2 theta_W <= b <= p^2 failures:", bad_ceil)
print("sqrt(b_p)/p >= sqrt(theta_W) failures:", bad_root)
print("'b_p > ceil(7p^2/24) iff p>=11' failures:", bad_ehps)
print("sqrt(b_p)/p < J(p) (Ellenberg-Gijswijt) failures among first 100 primes:", bad_eg)
for p in (3, 5, 7, 11, 13, 29):
    b = ceil(p*p*thW); be = ceil(p*p*E)
    print(f"p={p}: b_p={b}, EHPS ceil(7p^2/24)={be}, sqrt(b_p)/p={mp.nstr(mp.sqrt(b)/p,6)}, J(p)={mp.nstr(J(p),6)}")
for p, D in ((3, 4), (5, 10), (7, 19)):
    print(f"table p={p}: sqrt({D})/{p} = {mp.nstr(mp.sqrt(D)/p,6)}")
print("known small-p comparisons: 2.2202/3 =", 2.2202/3, " 2.2208/3 =", 2.2208/3, " 35^(1/3)/5 =", 35**(1/3)/5)
