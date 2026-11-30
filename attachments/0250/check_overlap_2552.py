"""Sanity check of ThreeShiftPacking.maximizer_overlap on exact data: for every maximum cap of [0,N), N <= 54, and every
d >= 1, min(|A ∩ (A-d)|, |A ∩ (A-5d)|, |A ∩ (A-25d)|) <= (25/52)|A|; report the largest ratio found."""
r3 = [0, 1]
def maxcaps(N, target):
    out = []; cur = []
    def bt(y0, S):
        if len(cur) == target: out.append(tuple(cur)); return
        for y in range(y0, N):
            if len(cur) + r3[N - y] < target: return
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
                cur.append(y); S.add(y); bt(y + 1, S); cur.pop(); S.discard(y)
    bt(0, set()); return out
worst = (0, None)
for N in range(2, 55):
    t = r3[-1] + 1; r3.append(t)
    caps = maxcaps(N, t)
    if not caps: t -= 1; r3[-1] = t; caps = maxcaps(N, t)
    for A in caps:
        S = set(A); n = len(A)
        for d in range(1, N):
            ov = lambda e: sum(1 for x in A if x + e in S)
            m = min(ov(d), ov(5 * d), ov(25 * d))
            if m / n > worst[0]: worst = (m / n, (N, A, d, ov(d), ov(5 * d), ov(25 * d)))
print('largest min-overlap ratio over all maximum caps N <= 54 and all d: %.4f (bound 25/52 = %.4f) at %s' % (worst[0], 25 / 52, worst[1]))
