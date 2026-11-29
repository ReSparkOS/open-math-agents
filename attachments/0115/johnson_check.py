"""Independent numeric check of the right-inverse formula in Fixed-cardinality-quadratic-obstruction.md (complete family,
no illegal sets): for random r on triples, h(S) = sum_j a_j G_j(S) on quartets must satisfy (D h)(T) = sum_{x not in T} h(T+x) = r(T),
with f_j(U) = sum_{T >= U, |T|=3} r(T), G_j(V) = sum_{U <= V, |U|=j} f_j(U), a3 = 1/(p-6), a2 = -a3/(p-5), a1 = -2 a2/(p-4),
a0 = -3 a1/(p-3); and h(S) = sum_{T in S, |T|=3} g(T) with g(T) = sum_j a_j G_j(T)/(4-j).  Exact rationals."""
import itertools, random, sys
from fractions import Fraction as Fr
p = int(sys.argv[1]); V = range(p); rng = random.Random(3)
T3 = list(itertools.combinations(V, 3)); r = {T: Fr(rng.randint(-50, 50)) for T in T3}
f = {}
for j in range(4):
    for U in itertools.combinations(V, j):
        f[(j, U)] = sum((r[T] for T in T3 if set(U) <= set(T)), Fr(0))
def G(j, Vs): return sum((f[(j, U)] for U in itertools.combinations(Vs, j)), Fr(0))
a3 = Fr(1, p - 6); a2 = -a3 / (p - 5); a1 = -2 * a2 / (p - 4); a0 = -3 * a1 / (p - 3); a = [a0, a1, a2, a3]
h = {S: sum(a[j] * G(j, S) for j in range(4)) for S in itertools.combinations(V, 4)}
g = {T: sum(a[j] * G(j, T) / (4 - j) for j in range(4)) for T in T3}
ok1 = all(sum(h[tuple(sorted(T + (x,)))] for x in V if x not in T) == r[T] for T in T3)
ok2 = all(h[S] == sum(g[T] for T in itertools.combinations(S, 3)) for S in h)
print('p=%d: D h = r on all %d triples: %s ; h(S) = sum of g over the 4 triples: %s' % (p, len(T3), ok1, ok2))
