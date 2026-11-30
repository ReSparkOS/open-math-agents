"""Check an oblique deletion, and optimize its limiting area by concavity.

The guard, roof and original upper walls are those of the three-support tile.
The parameter v used here is independent of the original shoulder height H-h.
"""
from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import lru_cache
from io import StringIO
from math import isqrt
import argparse

import phase23_piecewise_capped as geometry
from phase23_slant_parameter_certificate import logrange


original = tuple(geometry.profile.slants)
g = min(slope for _, slope in original)
half = F(1, 2)
upper = (geometry.A-half)/g
scale = 10**14


def envelope(t):
    return min(beta+slope*(t-geometry.h) for beta, slope in original)


def check_domain():
    """Hypotheses for the cross-sections and the exact triangular price."""
    assert upper < geometry.B-geometry.A
    assert min(beta for beta, _ in original) > g*upper
    assert 0 < envelope(geometry.h) < envelope(geometry.H)
    assert envelope(geometry.H) < min(F(1, 4), geometry.L-geometry.H)
    assert geometry.L-geometry.h < half
    assert geometry.C0 > half
    # After the nominal triangle meets y=0, its removal area grows faster
    # than the support of all three sheets combined can grow.
    assert geometry.A-half < F(1,5) < min(half,g*(geometry.B-geometry.A))
    assert (geometry.A-half)/g > 3*(geometry.H-geometry.h)/4
    assert envelope(geometry.H) < F(1,5)
    # The zero-sheet floor is above the guard threshold even before the
    # shoulder expands. Moving the shoulder left can only raise this floor.
    z3=geometry.z3
    a=z3.Real("zero_floor_abscissa")
    s=z3.SolverFor("QF_NRA")
    s.add(a>=0, a<=half, geometry.K*(geometry.C0-a/2)>=
          geometry.profile.roof(a/2)*(geometry.C0-a))
    assert s.check()==z3.unsat


def set_trade(v, trim):
    assert 0 <= v <= upper
    geometry.eps, geometry.C = trim, geometry.C0+trim
    geometry.profile.slants = [(beta-g*v, slope) for beta, slope in original]


@lru_cache(None)
def zone(v, trim=F(0)):
    set_trade(v, trim)
    lo, hi = geometry.measure(F(0))
    charge = g*v*v/2
    return F(((lo-charge)*scale).__floor__(), scale), F(((hi-charge)*scale).__ceil__(), scale)


def point(lo, hi):
    return ((lo*scale).__floor__(), (hi*scale).__ceil__())


def coefficient(lo, hi):
    den = 10**10
    low2, high2 = logrange(F(2))
    l = den**2 * 4*logrange(1/hi)[0]/high2
    h = den**2 * 4*logrange(1/lo)[1]/low2
    return isqrt(l.__floor__()), isqrt(h.__floor__())+1, den


def optimize():
    """Bracket the unique maximizer by comparisons from strict concavity."""
    l, r = F(0), upper
    while r-l > F(1, 10**6):
        # Round the probes out to fixed denominator, to keep exact logs short.
        p = F((((2*l+r)/3)*10**10).__floor__(), 10**10)
        q = F((((l+2*r)/3)*10**10).__ceil__(), 10**10)
        lp, hp = zone(p)
        lq, hq = zone(q)
        assert l < p < q < r
        if hp < lq:
            l = p
        elif hq < lp:
            r = q
        else:
            # Already close to the top; two probes very nearly tied.
            mid = (l+r)/2
            lm, _ = zone(mid)
            if max(hp,hq) < lm:
                l,r=p,q
            else:
                break
    mid = (r+l)/2
    lo, high = zone(mid)
    # Concavity: the one-sided secant from l-delta to l bounds all later
    # slopes. If that slope is negative, l itself already bounds the peak.
    delta = r-l
    _, hl = zone(l)
    ll_before, _ = zone(l-delta)
    assert delta > 0 and l > delta
    hi = hl + max(F(0), hl-ll_before)
    assert lo <= hi
    return l, r, lo, hi


def verify_rows(v):
    set_trade(v, geometry.tile.eps)
    def keep(x,s):
        return x-half+g*(s-geometry.A) > g*v
    with redirect_stdout(StringIO()):
        counts=geometry.check_rows(geometry.tile,geometry.profile,keep)
    assert sum(counts.values())==211
    return counts


def verify_uniform_rows():
    """Let the solver choose any displacement in [0,1/5] in every query."""
    z3=geometry.z3
    raw=z3.Real("triangle_displacement")
    U=z3.If(raw<0,0,z3.If(raw>F(1,5),z3.RealVal("1/5"),raw))
    geometry.profile.slants=[(beta-U,slope) for beta,slope in original]
    def keep(x,s):
        return x-half+g*(s-geometry.A)>U
    with redirect_stdout(StringIO()):
        counts=geometry.check_rows(geometry.tile,geometry.profile,keep)
    assert sum(counts.values())==211
    return counts


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rows',action='store_true')
    parser.add_argument('--uniform-rows',action='store_true')
    args=parser.parse_args()
    check_domain()
    print('domain v in [0,',upper,'] slope',g)
    l,r,lo,hi=optimize()
    print('unique limiting maximizer v in',l,r)
    print('maximum limiting area (scaled by 10^14)',*point(lo,hi))
    print('limiting coefficient numerator bounds and denominator',*coefficient(lo,hi))
    for v in [F(1,64),F(1,32),F(round((r+l)/2*1024),1024)]:
        z=zone(v)
        trimmed=zone(v,geometry.tile.eps)
        print('v',v,'u',g*v,'limiting area',*point(*z),'trimmed area',*point(*trimmed),
              'trimmed coefficient',*coefficient(*trimmed))
        if args.rows:
            print('UNSAT physical/score checks',sum(verify_rows(v).values()))
    if args.uniform_rows:
        print('UNSAT physical/score checks with variable 0≤u≤1/5',sum(verify_uniform_rows().values()))
