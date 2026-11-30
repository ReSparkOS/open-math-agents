"""Move each intercept separately; physical finite-trim verification on request."""
import argparse
from fractions import Fraction as F

from phase25_active_corner import OLD, p


def measure_shifts(shifts, verify_rows):
    # The explicit old cut is sufficient: ell(n-t)-l(n) <= max_i(u_i-g_i*t).
    slopes = [g for _, g in OLD]
    assert max(shifts) < p.A-F(1,2)
    assert all(0 < u/g < p.H-p.h for u,g in zip(shifts,slopes))
    ends = [(F(0), F(0)), *[(-u, g) for u,g in zip(shifts,slopes)]]
    cost = -sum((r-l)*(b+g*(r+l)/2)
                for l,r,(b,g) in p.cells(ends,F(0),p.B-p.A))
    p.profile.slants = [(b-u,g) for (b,g),u in zip(OLD,shifts)]
    try:
        lo,hi = p.measure(F(0))
        if verify_rows:
            def keep(x,s):
                return p.z3.And(*[x-F(1,2)+g*(s-p.A)>u for u,g in zip(shifts,slopes)])
            counts = p.check_rows(p.tile,p.profile,keep)
            assert sum(counts.values()) == 211
    finally:
        p.profile.slants = list(OLD)
    s = 10**12
    return ((lo-cost)*s).__floor__(), ((hi-cost)*s).__ceil__()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows',action='store_true', help='check the final vector with exact SMT')
    args = parser.parse_args()
    u = min(g for _,g in OLD)*F(33,1024)
    step = F(1,100000)
    for v in ((0,0,0),(1,0,0),(0,1,0),(0,0,1),(-1,0,1)):
        lo,hi = measure_shifts([u+k*step for k in v], args.rows and v==(-1,0,1))
        print('increments in 1/100000',v,'area at trim 1e-9 (trillionths)',lo,hi,flush=True)


if __name__=='__main__':
    main()
