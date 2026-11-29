"""Exact symbolic checks for the four-lift obstruction (requires z3-solver)."""

from fractions import Fraction as F

import z3


L, N, EPS, ETA = F(1, 2), F(1, 3), F(1, 10**6), F(1, 60000)
a, b, n, A, B, m = z3.Reals("a b n A B m")


def inside(a0, b0, n0):
    return z3.And(a0 > 0, b0 > 0, n0 > ETA, n0 < N, a0 + b0 + n0 == L)


def old_low(x, y):
    return z3.And(x > L, x < 1, y > 0, y < 1, x+y > F(2, 3), x+y < F(7, 6))


def old_right(x, y):
    return z3.And(x > L, x < 1, y > 0, y < L, x+y > F(7, 6)+EPS, x+y < F(5, 4))


def minimum(*args):
    v = args[0]
    for x in args[1:]:
        v = z3.If(v < x, v, x)
    return v


def verify(label, hypothesis, conclusion):
    test = z3.SolverFor("QF_LRA")
    test.add(hypothesis)
    assert test.check() == z3.sat, f"vacuous: {label}"
    test.add(z3.Not(conclusion))
    result = test.check()
    if result != z3.unsat:
        raise AssertionError((label, result, test.model()))
    print(label)


def lift(ax, bx, i, j):
    return (1-ax+i)/2, (1-bx+j)/2


def exact_row(p, q, r, carry):
    return z3.And(*(px+qx == 2*rx+k for px, qx, rx, k in zip(p,q,r,carry)))


def check():
    # Every sufficiently low middle has an incoming odd endpoint.
    aq = z3.If(A >= B, A-2*m, A)
    bq = z3.If(A >= B, B, B-2*m)
    p = (1-A+aq/2, L-B+bq/2)
    verify("both bottom corners: explicit incoming 10",
           z3.And(inside(A,B,m), m < F(1,10)),
           z3.And(inside(aq,bq,3*m), old_right(*p),
                  exact_row(p,lift(aq,bq,1,0),lift(A,B,1,0),(0,0))))

    # The limiting old point is strictly in P, so a whole neighborhood
    # of the prescribed corner retains the same carry and old polygon.
    p = (L+a/2, L-(L-N)+b/2)
    verify("top left corner: fixed 00 endpoint",
           inside(a,b,n), z3.And(old_low(*p),
                                  exact_row(p,lift(a,b,0,0),lift(0,L-N,1,0),(-1,0))))
    p = (1-(L-N)+a/2, b/2)
    verify("top right corner: fixed 11 with a below one third",
           z3.And(inside(a,b,n), a < F(1,3)), z3.And(old_low(*p),
                     exact_row(p,lift(a,b,1,1),lift(L-N,0,1,0),(0,0))))

    # The last regime admits two explicitly paired returns. The minima
    # are piecewise linear, so the proof uses rational linear arithmetic.
    d = minimum(N-2*n, L-2*n-a/2, F(1,6)-2*EPS)/4
    m1 = 2*n+d
    b1 = minimum(b, L-m1-a/2)/4
    a1 = L-m1-b1
    p = (1-a1+a/2, -b1+b/2)
    u = (1-a+a1/2, L-b+b1/2)
    q11, q10 = lift(a,b,1,1), lift(a,b,1,0)
    r10 = lift(a1,b1,1,0)
    verify("large-a 11: exact positive two-cycle and endpoint separation",
           z3.And(inside(a,b,n), a >= F(1,3)),
           z3.And(d > 0, inside(a1,b1,m1), old_low(*p), old_right(*u),
                  exact_row(p,q11,r10,(0,0)), exact_row(u,r10,q10,(0,0)),
                  q11[1]-p[1] > F(5,6)))


if __name__ == "__main__":
    check()
