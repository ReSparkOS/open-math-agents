"""Board 0056 check: the three interior 00 sites of the q = 24 half-torus witness, added to the sampled published set,
with deletions restricted to the five sites the witness removed.  Exact greedy decision (deletion-order
characterization, board 0045): a finite set is admissible iff its cousin classes can be deleted one at a time so that
no point of the class being deleted is the midpoint of two distinct points still present."""
import sys, json, itertools
from fractions import Fraction as Q
sys.path.insert(0, '.')
exec(open('analyze_witness.py').read().split("W = json.load")[0])
n = 12; q = 24; ph = (Q(1, 7), Q(2, 11))
REG = source_regions()
pt = lambda i, j: ((i + ph[0]) / q, (j + ph[1]) / q)
S0 = set((i, j) for i in range(q) for j in range(q) if any(inside(R, pt(i, j)) for R in REG))
INTERIOR = [(7, 11), (8, 11), (9, 10)]
UPPER = [(10, 23), (11, 22), (22, 11), (23, 10)]
FIFTH = (15, 1)
def admissible(Sset):
    present = set(Sset); alive = {}
    for p in Sset: alive.setdefault((p[0] % n, p[1] % n), []).append(p)
    def deletable(mem):
        for y in mem:
            for x in present:
                z = ((2 * y[0] - x[0]) % q, (2 * y[1] - x[1]) % q)
                if z != x and z in present and x != y and z != y: return False
        return True
    while alive:
        for c, mem in list(alive.items()):
            if deletable(mem):
                for p in mem: present.discard(p)
                del alive[c]; break
        else:
            return False
    return True
assert all(p not in S0 for p in INTERIOR) and all(p in S0 for p in UPPER + [FIFTH])
print('baseline S0 (%d sites) admissible: %s' % (len(S0), admissible(S0)))
base = (S0 | set(INTERIOR))
print('S0 + 3 interior, no deletions: %s' % admissible(base))
print('S0 + 3 interior - all five listed deletions: %s' % admissible(base - set(UPPER) - {FIFTH}))
print('S0 + 3 interior - the four upper-edge sites (fifth restored): %s' % admissible(base - set(UPPER)))
for u in UPPER:
    print('  restore %s as well (only three upper-edge deletions): %s' % (u, admissible(base - (set(UPPER) - {u}))))
for k in range(1, 4):
    ok = [c for c in itertools.combinations(UPPER + [FIFTH], k) if admissible(base - set(c))]
    print('deletion sets of size %d (within the five) that make it admissible: %s' % (k, ok))
for sub in itertools.combinations(INTERIOR, 2):
    best = min((k for k in range(0, 6) if any(admissible((S0 | set(sub)) - set(c)) for c in itertools.combinations(UPPER + [FIFTH], k))), default=None)
    print('only %s added: fewest deletions within the five = %s' % (list(sub), best))
for p in INTERIOR:
    best = min((k for k in range(0, 6) if any(admissible((S0 | {p}) - set(c)) for c in itertools.combinations(UPPER + [FIFTH], k))), default=None)
    print('only %s added: fewest deletions within the five = %s' % (p, best))
