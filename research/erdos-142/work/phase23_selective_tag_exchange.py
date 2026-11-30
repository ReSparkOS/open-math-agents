"""Exact algebraic checks for the two injective surgery-cost maps."""

from fractions import Fraction as F
from phase19_old_level_rows import z3


L, D, H, h = map(F, ("49/80", "107/560", "453/1120", "173/560"))
t0, t = map(F, ("963/17360", "33/560"))
B, c, old_min = map(F, ("123/112", "191/160", "67/112"))
half = F(1, 2)
a, n, s = z3.Reals("a n sigma")
R = z3.RealVal
checks = 0


def implies(assumptions, conclusion):
    global checks
    sol = z3.SolverFor("QF_NRA")
    sol.add(*assumptions, z3.Not(conclusion))
    result = sol.check()
    assert result == z3.unsat, (result, sol.model() if result == z3.sat else "")
    checks += 1


def lower_repair():
    z = D+2*n
    aa = L-z*(L-a)/n
    support = [n > t0, n < t, a < half, a*z > L*z-L*n]
    implies(support, z3.And(aa>0, aa<F(1, 44), z>F(749, 2480), z<h))
    implies(support, z3.And(a>F(343, 692), 2*z>F(346, 33)*n))
    A, N = L-(z+2*s)*(L-a)/n, z+s
    b, be = L-a-n, L-A-N
    p, q = 1-a+A/2, half-b+be/2
    inner = [*support, s>0, A>0, N<h]
    implies(inner, z3.And(A<F(1, 44), be>0, p>half, p<1, q>0, q<1,
                          p+q==B-s/2, p+q>old_min, p+q<c,
                          N*(L-a)<n*(L-A)))
    for i, j in ((1, 0), (0, 1), (0, 0)):
        # middle tags introduce arbitrary integer carries i,j, checked here
        implies(inner, z3.And(p+(1-A+1)/2-(1-a+i)==1-i,
                              q+(1-be)/2-(1-b+j)==-j))


def zero_exchange():
    # Restrict the numerators below the roof explicitly.
    den = L-a
    x, m = a/2, n*(L-a/2)/den
    domain = [a>0, a<half, n>0, a+n<L, m<H,
              m<L-x, z3.Or(m<h, m<h+x-F(11, 112))]
    b = L-a-n
    p, q = half-x+a/2, half-(L-x-m)+b/2
    implies(domain, z3.And(x>0, x<F(1, 4), m>0, p==half, q>0, q<1,
                          p+q>old_min, p+q<B, L-a/2>L-a))
    X, M = x-s, m+2*s
    P, Q = half-X+a/2, half-(L-X-M)+b/2
    inside = [*domain, s>0, X>0, M<H, M<L-X, z3.Or(M<h, M<h+X-F(11,112)),
              P+Q<B]
    implies(inside, z3.And(M*(L-a)>n*(L-X), P>half, P<1, Q>0, Q<1,
                          P+Q>old_min, P+Q<c))
    for i, j in ((1, 0), (0, 1), (0, 0)):
        implies(inside, z3.And(P+(1-a)/2-(1-X+i)==-i,
                               Q+(1-b)/2-(1-(L-X-M)+j)==-j))


if __name__ == "__main__":
    lower_repair()
    zero_exchange()
    print(f"{checks} symbolic real-arithmetic counterexample queries: all UNSAT.")
