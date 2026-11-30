"""Exact critical-cut fourth-sheet checks. Requires z3-solver; run without -O."""
from fractions import Fraction as F

import z3


L, h, d, c = F(5, 12), F(1, 4), F(1, 6), F(31, 24)
a, b, n, A, B, m, s, eps = z3.Reals("a b n A B m s eps")
half = F(1, 2)


def check(label, premises, claim):
    solver = z3.SolverFor("QF_LRA")
    solver.add(*premises)
    assert solver.check() == z3.sat, "empty premise: " + label
    solver.add(z3.Not(claim))
    assert solver.check() == z3.unsat, (label, solver.model())
    print(label)


def lower(x, y):
    return z3.And(x > half, x < 1, y > 0, y < 1,
                  x + y > F(2, 3), x + y < F(7, 6))


def right(x, y):
    return z3.And(x > half, x < 1, y > 0, y < half,
                  x + y > F(7, 6) + eps, x + y < c)


def lift(a0, b0, i, j):
    return (1 - a0 + i)/2, (1 - b0 + j)/2


def row(p, q, r, i=0, j=0):
    return z3.And(p[0] + q[0] == 2*r[0] + i, p[1] + q[1] == 2*r[1] + j)


strip = [a > 0, b > 0, n > 0, n < h, a + b + n == L,
         eps > 0, eps < F(1, 48)]
q11, q10 = lift(a, b, 1, 1), lift(a, b, 1, 0)


def main():
    p = (1-A+a/2, -B+b/2)
    pp = (1-a+A/2, half-b+B/2)
    r = lift(A,B,1,0)
    check("low 11: two physical midpoint rows with a lower and upper-right partner",
          strip + [n <= h-d, s > 0, 16*s <= a, 16*s <= b,
                   16*s <= F(1,48), A == a/2+2*s, B == b/2-s, m == L-A-B],
          z3.And(A > 0, B > 0, 2*n < m, m < h, lower(*p), right(*pp),
                 row(p,q11,r),row(pp,r,q10)))

    # Near the proposed top point the old second coordinate tends to zero.
    # B=b/2-s and m=h-s yield A=d-b/2+2s, and strict facets for small s.
    check("high 11: actual old lower rows converge to the reflected top middle",
          strip + [n > h-d, s > 0, 16*s < b, 16*s < h-n, A == d-b/2+2*s,
                   B == b/2-s, m == h-s],
          z3.And(A > 0,B > 0,n < m,m < h,A+B+m == L, lower(*p),row(p,q11,r)))

    check("opposite top corners are covered by 00 and any surviving 11",
          strip + [n > h-d],
          z3.And(lower(half+a/2, half-d+b/2),lower(1-d+a/2,b/2)))
    check("00 top-left test needs no lower bound on its level", strip,
          lower(half+a/2, half-d+b/2))

    # Any positive choice strictly smaller than these slacks suffices.
    e = 2*m+s
    delta = m+s
    aq = z3.If(A >= B,A-delta,A)
    bq = z3.If(A >= B,B,B-delta)
    op = (1-A+aq/2,half-B+bq/2)
    check("near-bottom odd incoming rows whenever m<h/2",
          [A>0,B>0,m>0,A+B+m==L,m<h/2, eps>0,eps<F(1,48),
           s>0, s<h-2*m, s<(L-3*m)/2, s<F(1,24)],
          z3.And(aq>0,bq>0,aq+bq+e==L,e<h,right(*op), row(op,lift(aq,bq,1,0),r)))

    # One-bit upper returns require both strict coordinate inequalities.
    for tag in ((1,0),(0,1)):
        end = lift(a,b,*tag)
        for cx in range(2):
            for cy in range(2):
                px,py=1-A-end[0]+cx,1-B-end[1]+cy
                upper_left = z3.And(px>0,px<half,py>half,py<1,
                                     px+py>F(7,6)+eps,px+py<c,2*px+py>F(3,2)+eps)
                base = strip+[A>0,B>0,m>0,m<h,A+B+m==L,z3.Or(right(px,py),upper_left)]
                solver = z3.SolverFor("QF_LRA")
                solver.add(*base,z3.Not(z3.And(a<2*A,b<2*B,n>2*m)))
                assert solver.check()==z3.unsat, (tag,cx,cy,solver.model())
    print("all eight one-bit upper-return carry cases")

    raw = F(49,192) + ((L-h/2)**2-d**2)/2
    assert raw == F(109,384) < F(7,24)
    print("four completely full sheets if eta>=h/2: area <=",raw)


if __name__ == "__main__":
    main()
