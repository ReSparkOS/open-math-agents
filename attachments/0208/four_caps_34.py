"""Exhaustive check that Z/35 is not covered on 34 sites by 4 disjoint caps: sizes <= r_3(Z/35) = 9 and 34 = 9+9+9+7 or
9+9+8+8 force two 9-point classes; for every disjoint pair of 9-caps, the other two classes must be disjoint caps of
total >= 16 inside the 17 leftover sites. Also counts triples of pairwise disjoint 9-caps (0205 says 420)."""
import itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n = 35; h = (n + 1) // 2
ROWS = [(x, ((x + z) * h) % n, z) for x, z in itertools.combinations(range(n), 2)]
def is_cap(S): S = set(S); return not any(((x + z) * h) % n in S for x, z in itertools.combinations(sorted(S), 2))
def caps_of_size(k):
    pool = IDPool(); X = lambda v: pool.id(v); cnf = CNF()
    for (x, y, z) in ROWS: cnf.append([-X(x), -X(y), -X(z)])
    cnf.extend(CardEnc.equals([X(v) for v in range(n)], bound=k, vpool=pool, encoding=EncType.seqcounter).clauses)
    out = []
    with Solver(name='cd19', bootstrap_with=cnf.clauses) as s:
        while s.solve():
            mod = set(l for l in s.get_model() if l > 0); C = frozenset(v for v in range(n) if X(v) in mod)
            assert is_cap(C); out.append(C); s.add_clause([-X(v) for v in C])
    return out
def two_caps_total(R):
    """largest total of two disjoint caps of Z/35 inside R (R small): exact by SAT, decreasing bound"""
    R = sorted(R); A = set(R); rows = [(x, y, z) for (x, y, z) in ROWS if x in A and y in A and z in A]
    for m in range(len(R), -1, -1):
        pool = IDPool(); X = lambda v, c: pool.id((v, c)); cnf = CNF()
        for v in R: cnf.append([-X(v, 0), -X(v, 1)])
        for (x, y, z) in rows:
            for c in (0, 1): cnf.append([-X(x, c), -X(y, c), -X(z, c)])
        cnf.extend(CardEnc.atleast([X(v, c) for v in R for c in (0, 1)], bound=m, vpool=pool, encoding=EncType.seqcounter).clauses)
        with Solver(name='cd19', bootstrap_with=cnf.clauses) as s:
            if s.solve(): return m
t0 = time.time()
c9 = caps_of_size(9); c10 = caps_of_size(10)
print('caps of size 9: %d, of size 10: %d [%.0fs]' % (len(c9), len(c10), time.time() - t0), flush=True)
pairs = [(A, B) for A, B in itertools.combinations(c9, 2) if not (A & B)]
triples = [(A, B, C) for (A, B) in pairs for C in c9 if C > max(A, B, key=sorted) and False]
cnt3 = sum(1 for A, B, C in itertools.combinations(c9, 3) if not (A & B) and not (A & C) and not (B & C))
print('disjoint pairs of 9-caps: %d; pairwise disjoint triples: %d [%.0fs]' % (len(pairs), cnt3, time.time() - t0), flush=True)
from collections import Counter
dist = Counter(two_caps_total(set(range(n)) - A - B) for A, B in pairs)
print('over all disjoint 9-cap pairs, largest two-cap total in the 17 leftover sites:', dict(sorted(dist.items())), flush=True)
print('max four-cap total containing two 9-caps: %d -> 34 sites %s [%.0fs]' % (18 + max(dist), 'IMPOSSIBLE' if 18 + max(dist) < 34 else 'POSSIBLE', time.time() - t0))
