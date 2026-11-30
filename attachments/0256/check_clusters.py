"""Check of the anchored note's sharpness clusters on small instances: sites l + K^i (3M + x - t*[l=9]), x in X,
l in {0,4,9}, K = 64M + 64; union is a cap; each cluster has exactly R = 2*mult(t) ordered unit rows, none across
clusters; and |S_i||S_j| <= 2|S_i + S_j| for random subsets of different clusters."""
import random, collections, itertools
def is_cap(A):
    S = set(A); return not any((a + c) % 2 == 0 and (a + c) // 2 in S for a in A for c in A if a < c)
def unit_rows(A):
    S = set(A); return [(x, (x + z - 1) // 2, z) for x in A for z in A if (x + z - 1) % 2 == 0 and (x + z - 1) // 2 in S]
for X, M in (((0, 1, 4, 6, 10, 15, 17, 18, 22, 23, 25), 27), ((0, 1, 3, 4, 9, 10, 12, 13), 14)):
    res = collections.Counter(x + z - 2 * y for x in X for y in X for z in X)
    t, mult = max(((r, c) for r, c in res.items() if r != 0), key=lambda rc: rc[1])
    K = 64 * M + 64; k = 3
    clusters = [[l + K ** i * (3 * M + x - t * (l == 9)) for x in X for l in (0, 4, 9)] for i in range(1, k + 1)]
    U = sorted(set(itertools.chain(*clusters)))
    assert len(U) == sum(len(c) for c in clusters)
    rows = unit_rows(U)
    owner = {s: i for i, c in enumerate(clusters) for s in c}
    per = collections.Counter(owner[r[0]] for r in rows if owner[r[0]] == owner[r[1]] == owner[r[2]])
    cross = sum(1 for r in rows if not (owner[r[0]] == owner[r[1]] == owner[r[2]]))
    rng = random.Random(1); worst = 0
    for _ in range(2000):
        a, b = rng.sample(range(k), 2)
        Si = rng.sample(clusters[a], rng.randint(1, len(clusters[a]))); Sj = rng.sample(clusters[b], rng.randint(1, len(clusters[b])))
        worst = max(worst, len(Si) * len(Sj) / len({u + v for u in Si for v in Sj}))
    print('X=%s (M=%d): t=%d with multiplicity %d; union of %d clusters (%d sites) is a cap: %s; ordered unit rows per cluster %s (2*mult = %d); cross-cluster rows %d; max |Si||Sj|/|Si+Sj| over 2000 random cross pairs = %.3f (<= 2)' % (
        X, M, t, mult, k, len(U), is_cap(U), dict(per), 2 * mult, cross, worst))
