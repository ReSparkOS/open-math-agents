"""G7 steps 2-3: grid averaging and the torus <-> (Z/p)^2 midpoint correspondence,
tested on an explicit admissible block (EHPS block T_eps, height f_eps, as restated
in Section 2.1 of the paper), in exact rational arithmetic.
 (a) mean grid count over random translates ~ p^2 mu(T); best translate >= ceil(mean)
 (b) for D = grid indices in T: every row x+z=2y in (Z/p)^2, x != z, gives torus points
     with x'+z'-2y' in Z^2 and f(x')+f(z')-2f(y') >= |x'-z'|^2 > 0
 (c) converse: modular midpoint triples of grid points <=> x+z=2y in (Z/p)^2 (p=7, all triples)
Run: python3 grid_step_check.py"""
from fractions import Fraction as Fr
import random, math
random.seed(142)
eps = Fr(1, 100)
h = Fr(1, 2)
def inT(x):
    a, c = x; s = a + c
    if not (0 < a < 1 and 0 < c < 1): return False
    if h <= a < 1 and Fr(2,3) < s <= Fr(7,6): return True
    if h <= a < 1 and c < h and Fr(7,6)+eps <= s <= Fr(17,12): return True
    if a < h and h <= c and Fr(7,6)+eps <= s <= Fr(17,12) and 2*a + c >= Fr(3,2)+eps: return True
    return False
def g(t): return t*t if t < h else (t-h)**2
def f(x): return 24/eps**2*(x[0]+x[1])**2 + 6*g(x[0])
def frac(q): return q - (q.numerator // q.denominator)
rows = 0; fails = 0; minratio = None
for p in [3,5,7,11,13,17,19,23,29,31]:
    inv2 = (p+1)//2; counts = []; best = 0
    for trial in range(300):
        tau = (Fr(random.randrange(1, 10**6), 10**6*p), Fr(random.randrange(1, 10**6), 10**6*p))
        pt = {(i,j): (frac(tau[0]+Fr(i,p)), frac(tau[1]+Fr(j,p))) for i in range(p) for j in range(p)}
        D = [x for x in pt if inT(pt[x])]; counts.append(len(D)); best = max(best, len(D))
        if trial < 30:
            Ds = set(D)
            for x in D:
                for z in D:
                    if x == z: continue
                    y = (((x[0]+z[0])*inv2) % p, ((x[1]+z[1])*inv2) % p)
                    X, Y, Z = pt[x], pt[y], pt[z]
                    assert (X[0]+Z[0]-2*Y[0]).denominator == 1 and (X[1]+Z[1]-2*Y[1]).denominator == 1
                    if y in Ds:
                        rows += 1
                        gain = f(X)+f(Z)-2*f(Y); d2 = (X[0]-Z[0])**2+(X[1]-Z[1])**2
                        if not (gain >= d2 > 0): fails += 1
                        r = gain/d2; minratio = r if minratio is None or r < minratio else minratio
    mean = Fr(sum(counts), len(counts))
    print(f"p={p}: mean count/p^2 = {float(mean)/p/p:.5f}, best {best}, ceil(mean) {math.ceil(mean)}, best>=ceil(mean): {best >= math.ceil(mean)}")
print("ordered rows checked:", rows, " failures:", fails, " min gain/|x-z|^2:", float(minratio))
p = 7; tau = (Fr(1,1000), Fr(3,1000))
pt = {(i,j): (frac(tau[0]+Fr(i,p)), frac(tau[1]+Fr(j,p))) for i in range(p) for j in range(p)}
bad = sum((all((pt[x][t]+pt[z][t]-2*pt[y][t]).denominator == 1 for t in (0,1)) !=
           all((x[t]+z[t]-2*y[t]) % p == 0 for t in (0,1))) for x in pt for z in pt for y in pt)
print("p=7 converse over all 49^3 triples, mismatches:", bad)
print("EHPS area 7/24 - eps =", float(Fr(7,24)-eps))
