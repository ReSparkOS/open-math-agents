"""Try to break the positive digit-phase observation: (1) products 81*E2 + E1 of balanced 9-caps (balanced everywhere at
n = 3) tested at n = 7; (2) large random-greedy + local-search caps in [0,81), [0,243), [0,729), best ratio."""
import sys, time, random
sys.path.insert(0, '.')
from phase_test import best_phase, is_cap
def bt_caps(N, minsize):
    out = []
    def bt(x, cur, S):
        if len(cur) >= minsize: out.append(tuple(cur))
        for y in range(x, N):
            if len(cur) + (N - y) < minsize: break
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
                cur.append(y); S.add(y); bt(y + 1, cur, S); cur.pop(); S.discard(y)
    bt(0, [], set()); return out
c9 = [c for c in bt_caps(27, 9) if len(c) == 9]
bal = [c for c in c9 if best_phase(list(c), 3)['balanced_everywhere']]
print('balanced 9-caps at n=3: %d' % len(bal), flush=True)
random.seed(1); t0 = time.time()
pairs = [(bal[i], bal[j]) for i in range(len(bal)) for j in range(len(bal))]
random.shuffle(pairs)
worst = None; nbal = 0; tested = 0
for E2, E1 in pairs[:150]:
    A = [81 * h + e for h in E2 for e in E1]
    if not is_cap(A): continue
    r = best_phase(A, 7); tested += 1
    if r['balanced_everywhere']: nbal += 1
    if worst is None or r['ratio'] < worst[0]: worst = (r['ratio'], E2, E1, r['best_block'], r['active_blocks'])
print('(1) 81*E2 + E1 over %d random pairs of balanced 9-caps: balanced everywhere in %d; smallest best ratio %.4f (E2=%s, E1=%s, block %s, %d active blocks) [%.0fs]' % (
    tested, nbal, worst[0], worst[1], worst[2], worst[3], worst[4], time.time() - t0), flush=True)
def big_cap(N, iters, seed):
    rng = random.Random(seed); best = []
    for it in range(iters):
        order = list(range(N)); rng.shuffle(order); S = set()
        for y in order:
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) and not ((2 * y - a) in S and 0 <= 2 * y - a < N) and not ((2 * a - y) in S and 0 <= 2 * a - y < N) for a in S):
                S.add(y)
        if len(S) > len(best): best = sorted(S)
    return best
for n, iters in ((4, 3000), (5, 1500), (6, 300)):
    res = []
    for seed in range(3):
        A = big_cap(3 ** n, iters, seed); assert is_cap(A)
        r = best_phase(A, n)
        res.append((len(A), r['best_class'], round(r['ratio'], 4), r['best_block'], r['active_blocks'], r['balanced_everywhere']))
    print('(2) n=%d, [0,%d): random-greedy caps (size, best class, ratio, block, active blocks, balanced): %s [%.0fs]' % (n, 3 ** n, res, time.time() - t0), flush=True)
