"""Checks for 'Rounded midpoints in translated integer quotients': exact one-row probabilities P_B(d) = |B - 2(d mod B) - 1|/B
for B <= 40, d < 6B (all offsets); the doubling identity P_q = |2P_2q - 1|; the q/2q mixture >= 1/3 for every d; the
kappa_m family: min over d of the mixture probability vs kappa_m for M = lcm(1..m), m <= 6."""
from fractions import Fraction as F
from math import comb, gcd
from functools import reduce
def P(B, d):
    good = 0
    for t in range(B):
        y = 10 * B; x, z = y - d, y + d + 1
        f = lambda s: (s + t) // B
        if f(x) + f(z) == 2 * f(y): good += 1
    return F(good, B)
ok1 = all(P(B, d) == F(abs(B - 2 * (d % B) - 1), B) for B in range(1, 41) for d in range(0, 6 * B))
ok2 = all(P(q, d) == abs(2 * P(2 * q, d) - 1) for q in range(1, 21) for d in range(0, 8 * q))
mix = min(F(1, 3) * P(q, d) + F(2, 3) * P(2 * q, d) for q in range(1, 21) for d in range(0, 8 * q))
print('P_B formula, B<=40, d<6B:', ok1, '; doubling identity q<=20:', ok2, '; min q/2q mixture over q<=20, d<8q:', mix)
for m in range(2, 7):
    M = reduce(lambda a, b: a * b // gcd(a, b), range(1, m + 1)) * 2
    den = comb(m + 1, 2)
    kappa = F(comb((m + 1) // 2, 2) + comb((m + 2) // 2, 2), den)
    worst = min(sum(F(m + 1 - j, den) * P(M // j, d) for j in range(1, m + 1)) for d in range(0, 3 * M))
    print('m=%d M=%d: min over d < 3M of the mixture = %s (%.4f) >= kappa_m = %s (%.4f): %s' % (m, M, worst, float(worst), kappa, float(kappa), worst >= kappa))
