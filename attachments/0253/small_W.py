"""Max rounded-midpoint count W over m-point ordinary caps in [0,L) (exhaustive, smallest site 0), small m.
W counts unordered opposite-parity pairs x < z with (x+z-1)/2 in A (middle may equal the smaller endpoint)."""
import sys, time
L = int(sys.argv[1]); M = int(sys.argv[2])
best = {m: (0, None) for m in range(2, M + 1)}
t0 = time.time()
def W(A, S):
    return sum(1 for x in A for z in A if x < z and (x + z) % 2 == 1 and (x + z - 1) // 2 in S)
cur = [0]; S = {0}
def bt(y0):
    m = len(cur)
    if m >= 2:
        w = W(cur, S)
        if w > best[m][0]: best[m] = (w, tuple(cur))
    if m == M: return
    for y in range(y0, L):
        if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
            cur.append(y); S.add(y); bt(y + 1); cur.pop(); S.discard(y)
bt(1)
print('L=%d: max W by m: %s [%.0fs]' % (L, {m: best[m][0] for m in best}, time.time() - t0))
print('witnesses:', {m: best[m][1] for m in best})
