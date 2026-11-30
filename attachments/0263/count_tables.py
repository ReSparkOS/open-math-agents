"""Counts of labelled n x n tables with exactly t cells: (a) row and column monotone; (b) full product order
(label(i,j) < label(i',j') whenever i <= i', j <= j', both labelled, cells distinct)."""
import itertools, sys
from functools import lru_cache
def counts(n, t):
    opts = [tuple(zip(c, l)) for s in range(n + 1) for c in itertools.combinations(range(n), s) for l in itertools.combinations(range(n), s)]
    def make(product):
        @lru_cache(None)
        def cnt(i, colmax, have):
            if i == n: return 1 if have == t else 0
            pm = list(colmax)
            if product:
                for j in range(1, n): pm[j] = max(pm[j], pm[j - 1])
            tot = 0
            for opt in opts:
                if have + len(opt) > t or have + len(opt) + n * (n - 1 - i) < t: continue
                if any(lab <= pm[c] for c, lab in opt): continue
                nm = list(colmax)
                for c, lab in opt: nm[c] = max(nm[c], lab)
                tot += cnt(i + 1, tuple(nm), have + len(opt))
            return tot
        return cnt(0, tuple([-1] * n), 0)
    return make(False), make(True)
for n, t in ((4, 10), (4, 11), (5, 13), (5, 14)):
    a, b = counts(n, t)
    print('n=%d, exactly %d cells: row/column monotone %d ; full product order %d' % (n, t, a, b))
