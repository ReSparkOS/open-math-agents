"""Recheck every positive-trim physical row and the area after a triangular old cut."""
from fractions import Fraction
from math import log2, sqrt

import phase25_corner_trade as rectangle


def main():
    v = Fraction(1, 64)
    g = min(slope for _, slope in rectangle.original)
    u = g*v
    assert g == Fraction(47963977, 49970761)
    assert u + v < rectangle.p.A - Fraction(1, 2)
    # At fixed y=x1−1/2, t=s−A, the deleted triangle is bounded by
    # y=0, t=0 and y+g*t=u. The physical (x1,x2) Jacobian is one.
    recovered = u*v/2
    assert recovered == Fraction(47963977, 409360474112)
    for trim in (Fraction(0), Fraction(1,10**9)):
        lo, hi = rectangle.measure(v,trim)
        lo += recovered
        hi += recovered
        unit = 10**12
        print("trim",trim,"area numerator interval",int(lo*unit),-int(-hi*unit//1),
              "over",unit,"coefficient approximation",2*sqrt(log2(1/float(lo))))
    p = rectangle.p
    def lower_keep(x, s):
        return x-Fraction(1,2)+g*(s-p.A)>u
    cases = p.check_rows(p.tile,p.profile,lower_keep)
    assert sum(cases.values())==211
    print("physical and rank counterexample queries, all UNSAT:",sum(cases.values()))


if __name__=="__main__":
    main()

