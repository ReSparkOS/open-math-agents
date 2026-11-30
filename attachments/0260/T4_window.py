"""Finite-window lower-bound cross-check: X, Y 3-AP-free 4-sets in [0,W) with min 0 (translation), Z any 3-AP-free
4-set of sums; maximize #{(x,y): x + y in Z}.  Gives a lower bound only."""
import itertools, collections, sys
W = int(sys.argv[1])
def capfree(s): return not any(a + c == 2 * b for a, b, c in itertools.combinations(sorted(s), 3))
caps = [c for c in itertools.combinations(range(W), 4) if c[0] == 0 and capfree(c)]
best = (0, None)
for Xs in caps:
    for Ys in caps:
        cnt = collections.Counter(a + b for a in Xs for b in Ys)
        top = sorted(cnt.items(), key=lambda kv: -kv[1])
        if sum(v for _, v in top[:4]) <= best[0]: continue
        sums = [s for s, v in top if v >= 1]
        cand = [s for s, v in top[:10]]
        for Z in itertools.combinations(cand, 4):
            if capfree(Z):
                c = sum(cnt[z] for z in Z)
                if c > best[0]: best = (c, (Xs, Ys, tuple(sorted(Z))))
print('window [0,%d): %d caps with min 0; best count %d at %s' % (W, len(caps), best[0], best[1]))
