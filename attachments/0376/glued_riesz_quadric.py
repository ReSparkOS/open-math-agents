"""U1b glued test G1: 0305-shape Riesz-sifted endpoints aimed at a quadric spike.
Group G = (Z/p)^D, p odd prime.  phi(b) = sum_{k in {+-1,+-2}} e(kb/p)  (0305's phi_j).
Endpoint law (product kernel, the 0305 shape):  B ~ density prod_j (1 + w phi(b_j))  ('spread').
Aligned endpoint law:  the same weight restricted to the quadric cone U = {Q(b) = 0}, Q = sum b_j^2.
Spike: A_sp = U cap R with R of density rho, so the spike part of f1 at y is (rho/alpha) * P(y),
P(y) = Pr_b(y + b in U).  Generic value of p*P is 1.  A heavy spike needs p*P(y) >> 1.

Exact character expansion (Gauss sums), checked by brute force for small (p, D):
  spread:  p*P(y) = sum_lam e(0) prod_j T(lam, y_j),  T(lam,y) = E_b (1+w phi(b)) e(lam (y+b)^2 / p);
           lam = 0 gives 1, so |p*P(y) - 1| <= (p-1) g^D.
  aligned: P(y) = N(y)/Z; for y != 0 the only non-Gauss terms are lam = -lam', contributing at most
           (1/p^2) * 4 w  (at most 4 values of lam' put 2 lam' y in {0,+-1,+-2}^D, each term <= w^{|supp y|} <= w),
           so p*P(y) <= 1 + 4w + O(p^2 g^D)  rigorously (see bound_aligned below).
  g := max over mu != 0 and eta of |E_b (1+w phi(b)) e((mu b^2 + eta b)/p)|  (computed exactly).
"""
import itertools, math
import numpy as np

def e(x, p): return np.exp(2j*np.pi*x/p)
def phi(b, p): return sum(e(k*b, p) for k in (1, -1, 2, -2)).real

def g_max(p, w):
    b = np.arange(p); wt = 1 + w*phi(b, p)
    best = 0.0
    for mu in range(1, p):
        for eta in range(p):
            best = max(best, abs(np.mean(wt*e(mu*b*b + eta*b, p))))
    return best

def bound_spread(p, D, w, g):        # max_y |p P(y) - 1|
    return (p-1)*g**D
def bound_aligned(p, D, w, g):       # max_{y != 0} p P(y)
    # Z >= 1/p - ((p-1)/p) g^D ;  N(y) <= Z/p + 4w/p^2 + ((p-1)^2/p^2) g^D + ((p-1)/p^2) g^D
    Zlo = 1/p - (p-1)/p*g**D
    if Zlo <= 0: return float('inf')
    Nhi_minus = 4*w/p**2 + ((p-1)**2 + (p-1))/p**2 * g**D
    return p*(1/p + Nhi_minus/Zlo)

def brute(p, D, w):
    pts = np.array(list(itertools.product(range(p), repeat=D)))
    wt = np.prod(1 + w*phi(pts, p), axis=1)
    Q = (pts**2).sum(1) % p
    U = Q == 0
    idx = {tuple(x): i for i, x in enumerate(pts)}
    sp_dev = 0.0; al_max = 0.0
    g = g_max(p, w)
    for y in pts:
        yb = (pts + y) % p
        inU = ((yb**2).sum(1) % p) == 0
        Ps = (wt*inU).sum()/wt.sum()
        sp_dev = max(sp_dev, abs(p*Ps - 1))
        if y.any():
            Pa = (wt*U*inU).sum()/(wt*U).sum()
            al_max = max(al_max, p*Pa)
    return sp_dev, bound_spread(p, D, w, g), al_max, bound_aligned(p, D, w, g)

if __name__ == '__main__':
    print("== brute-force check of the bounds (all y) ==")
    for p, D, w in [(11, 2, 0.3), (11, 3, 0.3), (13, 3, 0.2), (7, 4, 0.4)]:
        sd, bs, am, ba = brute(p, D, w)
        print(f"p={p} D={D} w={w}: spread max|pP-1| = {sd:.4f} <= bound {bs:.4f}: {sd <= bs+1e-12};"
              f"  aligned max_(y!=0) pP = {am:.4f} <= bound {ba:.4f}: {am <= ba+1e-12}")
    print("== g versus (1+4w)/sqrt(p) ==")
    for p in [11, 31, 101]:
        for w in [0.1, 0.3]:
            print(f"p={p} w={w}: g={g_max(p, w):.5f}, (1+4w)/sqrt(p)={(1+4*w)/math.sqrt(p):.5f}")
    print("== 0305 scale: D = m^3, w = 1/sqrt(m) (hyp-4 scale, see notes) ==")
    for p in [11, 31, 101]:
        for m in [10, 20, 40]:
            w = 1/math.sqrt(m); D = m**3; g = g_max(p, w)
            ls = math.log10(p-1) + D*math.log10(g)
            ba = bound_aligned(p, D, w, g)
            print(f"p={p} m={m} D={D} w={w:.3f}: log10 spread dev <= {ls:.1f};  aligned max pP <= {ba:.4f} (1+4w = {1+4*w:.4f}); 2^14 = 16384")
