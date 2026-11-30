"""Independent referee for 0257 (hexadecimal midpoint encoding).  My own enumeration; only the fixture draw (seed 14241,
same draw rule) follows the stated recipe.  Sites: role j rep r_j(x) = (a x + b_j) mod p kept iff 2 rep < p,
b2 = 2 b1 - b0 - a (defect +1; -1 variant: b2 = 2 b1 - b0 + a), integers 256 rep + tag_j, tags 0,4,9.
Words: 131 base-16 digits (low first, leading zeros).  Reject digit i of (u,v,s) iff (u_i + s_i - 2 v_i) mod 16 not in {0,1,15}."""
import itertools, random, sys
p = (1 << 521) - 1
K = 131
def hexw(r): return [(r >> (4 * i)) & 15 for i in range(K)]
def rejects(u, v, s): return sum(1 for a, b, c in zip(u, v, s) if (a + c - 2 * b) % 16 not in (0, 1, 15))
def is_cap(S):
    S = set(S); return all((x + z) % 2 or (x + z) // 2 not in S for x, z in itertools.combinations(S, 2))
def D_digit_bound(u, v, s):
    D = u + s - 2 * v                           # signed residual of the representatives
    Dm = D % 16 ** K                            # low K digits, also for negative D
    return sum(1 for i in range(K) if 3 <= (Dm >> (4 * i)) & 15 <= 12)
def fixture(A, defect=1, seed=14241, need=7):
    rng = random.Random(seed)
    unit = {(x, y, z) for x, y, z in itertools.product(A, repeat=3) if x + z - 2 * y == defect}
    for attempt in range(1, 400):
        a = rng.randrange(1, p); b0, b1 = rng.randrange(p), rng.randrange(p)
        bs = (b0, b1, (2 * b1 - b0 - defect * a) % p)
        charts = [{x: (a * x + b) % p for x in A if 2 * ((a * x + b) % p) < p} for b in bs]
        inh = [t for t in unit if all(t[j] in charts[j] for j in range(3))]
        if len(inh) >= need and min(map(len, charts)) >= 3: return attempt, charts
    raise SystemExit('no fixture')
def referee(name, A, defect=1, swap=False):
    attempt, charts = fixture(A, defect)
    if swap: charts = [charts[2], charts[1], charts[0]]
    tags = (0, 4, 9) if defect == 1 else (9, 4, 0)
    if swap: tags = tags[::-1]
    sites = {(j, x): 256 * r + tags[j] for j in range(3) for x, r in charts[j].items()}
    S = sorted(sites.values())
    # 1. actual integer rounded pairs, found from the integers alone
    Sset = set(S)
    pairs = [(x, z) for x, z in itertools.combinations(S, 2) if (x + z) % 2 == 1 and (x + z - 1) // 2 in Sset]
    # 2. transversal triples (X x Y x Z) on the representatives
    reps = [list(charts[j].values()) for j in range(3)]
    W = {r: hexw(r) for j in range(3) for r in reps[j]}
    true_t = []; false_rej = []; bound_ok = True
    for u, v, s in itertools.product(*reps):
        rj = rejects(W[u], W[v], W[s])
        if u + s == 2 * v:
            true_t.append((u, v, s)); assert rj == 0
        else:
            false_rej.append(rj); bound_ok &= rj >= D_digit_bound(u, v, s)
    # 3. nonconstant same-role triples, repeated sites included
    internal = []
    for j in range(3):
        for u, v, s in itertools.product(reps[j], repeat=3):
            if not (u == v == s):
                rj = rejects(W[u], W[v], W[s]); internal.append(rj); bound_ok &= rj >= D_digit_bound(u, v, s)
    words = [W[r] for j in range(3) for r in reps[j]]
    dmin = min(sum(a != b for a, b in zip(w1, w2)) for w1, w2 in itertools.combinations(words, 2))
    negD = sum(1 for u, v, s in itertools.product(*reps) if u + s - 2 * v < 0)
    print('%-38s draw %d, chart sizes %s, %d sites, cap %s | integer rounded pairs %d, all-pass transversal %d | false transversal %d min rejected %d | internal nonconstant %d min %d | min distance %d | D-digit lower bound holds %s (%d triples with D<0)' % (
        name, attempt, [len(c) for c in charts], len(S), is_cap(S), len(pairs), len(true_t), len(false_rej), min(false_rej), len(internal), min(internal), dmin, bound_ok, negD))
A = (0, 4, 6, 7, 9, 13, 15, 16, 27)
referee('fixture A (as posted)', A)
referee('origin moved: A + 1000', tuple(x + 1000 for x in A))
referee('origin moved: A - 27 (negative sites)', tuple(x - 27 for x in A))
referee('endpoint roles swapped', A, swap=True)
referee('defect -1 rows (b2 = 2b1 - b0 + a)', A, defect=-1)
