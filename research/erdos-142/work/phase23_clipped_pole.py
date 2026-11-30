"""Exact physical-row and area certificate for a capped perspective denominator."""

from fractions import Fraction as F
from math import isqrt
from phase23_slant_area import logrange
import phase23_slant_rows as base


# Fix the old polygons and the entire linear outline before modifying the score.
hal = F(1, 2)
L, d, xi, anchor, cap = map(F, ("8/13", "13/42", "1/98", "11/117", "1/384"))
eps = F(1, 10**9)
c, A = (3-L)/2, F(3, 4)-d/2
B = A+hal
h, D, T = L-d, hal-L+d, B-1
v = min((d-T)/2, D/2)
H, K = h+v, (h+v-D)/2
C0, C = L-xi, L-xi+eps
root = C0-hal
mu = root/(2*root+anchor)**2
lam = (root+anchor)/(2*root+anchor)-mu*anchor
beta = T+xi*(lam+mu*D)
slope = 1-2*mu*xi


def physical_checks():
    # Replay the original physical modular row systems at *this* rational cut.
    for key, value in {"D0": d, "L": L, "h": h, "T": T, "D": D, "H": H,
                       "K": K, "A": A, "B": B, "c": c, "X": xi, "lam": lam,
                       "mu": mu, "eps": eps, "C0": C0, "C": C, "b0": beta,
                       "slope": slope}.items():
        setattr(base, key, value)
    base.run()
    z3 = base.z3
    a, n, b, m = z3.Reals("a_endpoint n_endpoint a_middle n_middle")
    def phi(at, pole=C0):
        if isinstance(at, (int, F)):
            return pole-max(at, cap)
        return pole-z3.If(at>cap, at, cap)
    z = D+2*m
    low_fail = n*phi(b) < m*phi(a)
    upper = [base.box(a, n), base.box(b, m), n>2*m, n*(C0-b)>=m*(C0-a)]
    base.no("upper clip", *upper, low_fail)
    lower = [base.box(a, n), base.box(b, m), base.linroof(a, n), n>z, m<K,
             z3.Or(m*phi(0)<z*phi(b), z3.And(z>h, m*phi(beta+slope*(z-h))<z*phi(b)))]
    base.no("lower clip", *lower, low_fail)
    base.no("finite clip margin", base.box(a, n), base.box(b, m), n>2*m,
            n*phi(b)>=m*phi(a), n*phi(b, C)<(1+eps)*m*phi(a, C))
    score = (1+eps)*base.roof(a/2)*phi(a, C)<n*phi(a/2, C)
    base.no("zero clip", base.box(a, n), base.box(b, m), base.linroof(b, m),
            2*b<a, score, n*phi(b, C)<(1+eps)*m*phi(a, C))
    base.no("zero above corner", base.box(a, n), score, n<=K)
    print("Additional clipped root, margin, and zero checks: all five UNSAT.")


def measure():
    beta_end = beta+slope*v
    roof = [(F(0), beta, h, F(0)), (beta, beta_end, h-beta/slope, 1/slope),
            (beta_end, L-H, H, F(0)), (L-H, hal, L, F(-1))]
    assert 0<2*cap<beta<beta_end<L-H<F(1, 4)
    assert (h-D)/2<K<L-hal
    uncut = sum((r-l)*(b+s*(l+r)/2) for l, r, b, s in roof)
    old = (F(1, 4)-(A-hal)**2)/2+(c-1)/2-eps/2-eps*(c-B-eps)
    # The original single-pole zero lower integral.
    baseline_lo = baseline_hi = F(0)
    for x, y, intercept, derivative in roof:
        l, r, s = 2*x, min(hal, 2*y), derivative/2
        if l>=r:
            continue
        poly = (r-l)*(2*(intercept+s*C)+s*(r+l))
        coeff = 2*C*(intercept+2*s*C)
        lo, hi = logrange((C-l/2)/(C-r/2))
        baseline_lo += poly-max(coeff*lo, coeff*hi)
        baseline_hi += poly-min(coeff*lo, coeff*hi)
    # Original zero area in [0,2cap], before its finite factor, minus the
    # area after clipping. The exact correction is confined to this interval.
    qlo, qhi = logrange(C/(C-cap))
    zero_cost_lo = h*(2*C*qlo-2*cap-cap**2/(2*(C-cap)))
    zero_cost_hi = h*(2*C*qhi-2*cap-cap**2/(2*(C-cap)))
    assert 0<zero_cost_lo<=zero_cost_hi
    zero_min = uncut-(1+eps)*(baseline_hi+zero_cost_hi)
    # A negative signed width (caused by eps) can lower the estimate by at
    # most eps*H per horizontal site since the uncapped margin is nonnegative.
    zero_max = uncut-(1+eps)*(baseline_lo+zero_cost_lo)+eps*H/2

    middle = (h-D)/2
    cut_lo = cut_hi = 0
    unit, bins = 10**19, 8192
    for l, r, tall in [(eps, middle, False), (middle, K, True)]:
        step = (r-l)/bins
        for i in range(bins):
            left, right = l+i*step, l+(i+1)*step
            zl, zr = D+2*left, D+2*right
            el = beta+slope*(zl-h) if tall else cap
            er = beta+slope*(zr-h) if tall else cap
            # Cap threshold always occurs at a>cap, since at a<=cap the
            # denominator is already globally maximal and z>m.
            assert el>=cap and er>=cap
            low = hal-C0+left*(C0-er)/zl
            high = hal-C0+right*(C0-el)/zr
            cut_lo += (max(0,low)*step*unit).__floor__()
            cut_hi += (max(0,high)*step*unit).__ceil__()
    odd_lo, odd_hi = uncut-eps/2-F(cut_hi,unit), uncut-eps/2-F(cut_lo,unit)
    lo, hi = old+(2*odd_lo+zero_min)/4, old+(2*odd_hi+zero_max)/4
    assert F("0.2962706") < lo <= hi
    exact_lo = exact_hi = F(0)
    for left, right, intercept, growth in (
            (eps, middle, cap, F(0)),
            (middle, K, beta+slope*(D-h), 2*slope)):
        low, high = integrated_corner(left, right, intercept, growth)
        exact_lo += low
        exact_hi += high
    assert F(cut_lo,unit)<=exact_lo<=exact_hi<=F(cut_hi,unit)
    l2 = old+(2*(uncut-eps/2-exact_hi)+zero_min)/4
    h2 = old+(2*(uncut-eps/2-exact_lo)+zero_max)/4
    assert lo<=l2<=h2<=hi
    # Every retained mixed row has score ratio >=1+eps. These prefactors
    # are sufficient to turn this ratio into a >5/2 height-rank gain.
    k = 20_000_000_000
    assert (1+k*eps)*(C-hal)/(C-cap) > F(5, 2)
    print("Positive-trim physical area:", (lo*10**11).__floor__(),
          "<= theta * 10^11 <=", (hi*10**11).__ceil__())
    print("Analytic integral enclosure:", (l2*10**12).__floor__(),
          "<= theta * 10^12 <=", (h2*10**12).__ceil__())
    print("Finite power:", k, "; grid height exponent 2.")


def integrated_corner(left, right, intercept, growth):
    q0 = (hal-C0)*D
    q1 = 2*(hal-C0)+C0-intercept
    q2 = -growth
    bounds = []
    if q2 == 0:
        root = -q0/q1
        bounds.append((root, root))
    else:
        disc = q1*q1-4*q2*q0
        if disc>=0:
            scale = 10**25
            floor = isqrt(disc.numerator*scale**2//disc.denominator)
            for sign in (-1, 1):
                two = sorted((-q1+sign*F(floor+x,scale))/(2*q2) for x in (0,1))
                bounds.append(tuple(two))
    cuts = sorted({left,right,*[x for pair in bounds for x in pair if left<x<right]})
    slope1 = q2/2
    offset = (q1-D*slope1)/2
    coeff = (q0-D*offset)/2
    lo = hi = F(0)
    for l,r in zip(cuts,cuts[1:]):
        m = (l+r)/2
        if any(a<m<b for a,b in bounds):
            # Elementary bound on the positive integrand on these tiny bins.
            assert hal-C0+r*(C0-intercept-growth*l)/(D+2*l) < 1
            hi += r-l
        elif q0+q1*m+q2*m*m>0:
            poly = (r-l)*(offset+slope1*(r+l)/2)
            lq, hq = logrange((D+2*r)/(D+2*l))
            lo += poly+min(coeff*lq,coeff*hq)
            hi += poly+max(coeff*lq,coeff*hq)
    return lo,hi


if __name__ == "__main__":
    physical_checks()
    measure()
