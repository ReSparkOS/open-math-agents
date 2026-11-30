"""Adversarial search: among many random maximal caps in [0,3^n), the smallest best-class ratio found at each size."""
import sys, random, time, collections
sys.path.insert(0, '.')
from phase_test import best_phase, is_cap
def greedy(N, rng):
    order = list(range(N)); rng.shuffle(order); S = set()
    for y in order:
        if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) and not (0 <= 2 * y - a < N and (2 * y - a) in S) and not (0 <= 2 * a - y < N and (2 * a - y) in S) for a in S):
            S.add(y)
    return sorted(S)
t0 = time.time()
for n, samples in ((4, 4000), (5, 800)):
    rng = random.Random(7 + n); best = collections.defaultdict(lambda: (9.9, None)); cnt = collections.Counter(); balanced = collections.Counter()
    for it in range(samples):
        A = greedy(3 ** n, rng)
        r = best_phase(A, n)
        s = len(A); cnt[s] += 1
        if r['balanced_everywhere']: balanced[s] += 1
        if r['ratio'] < best[s][0]: best[s] = (r['ratio'], A, r['best_block'], r['active_blocks'])
    top = sorted(cnt)[-5:]
    print('n=%d: %d random maximal caps; sizes %s' % (n, samples, dict(sorted(cnt.items()))), flush=True)
    for s in top:
        print('   size %d: smallest best ratio %.4f (block %s, %d active blocks), balanced everywhere in %d of %d; example %s' % (s, best[s][0], best[s][2], best[s][3], balanced[s], cnt[s], best[s][1]), flush=True)
    print('   [%.0fs]' % (time.time() - t0), flush=True)
