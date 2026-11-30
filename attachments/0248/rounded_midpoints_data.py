"""Exact data for the 0244 target: for every maximum ordinary cap of [0,N) (N up to NMAX), the number U of unordered
opposite-parity pairs whose lower rounded midpoint lies in A (= half the ordered solutions of x + z - 2y = 1), and the
energy ratio K = n^3 / E(A).  r_3 values computed incrementally with the usual suffix bound."""
import sys, time
NMAX = int(sys.argv[1])
r3 = [0, 1]
allmax = {}
def maxcaps(N, target):
    # all caps of [0,N) of size target containing 0 (WLOG by translation? no: keep all) -- enumerate with suffix bound
    out = []
    cur = []
    def bt(y0, S):
        if len(cur) == target: out.append(tuple(cur)); return
        for y in range(y0, N):
            if len(cur) + r3[N - y] < target: return
            ok = True
            for a in cur:
                if (a + y) % 2 == 0 and (a + y) // 2 in S: ok = False; break
            if ok:
                cur.append(y); S.add(y); bt(y + 1, S); cur.pop(); S.discard(y)
    bt(0, set())
    return out
t0 = time.time()
for N in range(2, NMAX + 1):
    t = r3[-1] + 1
    r3.append(t)                       # provisional upper bound r3(N) <= r3(N-1) + 1 for the suffix test
    found = maxcaps(N, t)
    if not found:
        t -= 1; r3[-1] = t; found = maxcaps(N, t)
    best = None
    for A in found:
        S = set(A); n = len(A)
        U = sum(1 for x in A for z in A if x < z and (x + z) % 2 == 1 and (x + z) // 2 in S)
        from collections import Counter
        c = Counter(x + z for x in A for z in A); E = sum(v * v for v in c.values())
        K = n ** 3 / E
        if best is None or U > best[0]: best = (U, K, A)
    minU = min(sum(1 for x in A for z in A if x < z and (x + z) % 2 == 1 and (x + z) // 2 in set(A)) for A in found)
    if N % 3 == 0 or N == NMAX:
        print('N=%3d r3=%2d  #max caps %5d  rounded-midpoint pairs U: min %3d max %3d  (max U/n^2 = %.3f, K at max-U cap %.2f)  [%.0fs]' % (
            N, t, len(found), minU, best[0], best[0] / t ** 2, best[1], time.time() - t0), flush=True)
