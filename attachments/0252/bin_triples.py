"""0251 experiment.  For every exact maximum ordinary cap of [0,N), N <= 60, every bin width B in {2,3,4,6,8,12} and
every offset o in [0,B): bins i(s) = floor((s + o)/B).  Rounded rows: unordered pairs x < z of opposite parity with
y = (x + z - 1)/2 in A, i.e. x + z - 2y = 1.  L = rows with z - x >= B whose bin indices i(x) < i(y) < i(z) form a
proper AP.  c_i = occupied sites of bin i; H = sum over occupied proper AP index triples of min(c_i c_j, c_i c_k, c_j c_k).
Report max and median of L/H (H > 0), a maximizing witness with per-triple counts, and the surviving share
L / #(rows with z - x >= B).  Repeat on the dyadic nine-site example {2^j - 1 : j < 9}."""
import statistics, collections, sys
r3 = [0, 1]; caps_by_N = {}
def maxcaps(N, target):
    out = []; cur = []
    def bt(y0, S):
        if len(cur) == target: out.append(tuple(cur)); return
        for y in range(y0, N):
            if len(cur) + r3[N - y] < target: return
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
                cur.append(y); S.add(y); bt(y + 1, S); cur.pop(); S.discard(y)
    bt(0, set()); return out
for N in range(2, 61):
    t = r3[-1] + 1; r3.append(t)
    c = maxcaps(N, t)
    if not c: t -= 1; r3[-1] = t; c = maxcaps(N, t)
    caps_by_N[N] = c
def analyse(A, B, o):
    S = set(A)
    rows = [(x, (x + z - 1) // 2, z) for x in A for z in A if x < z and (x + z) % 2 == 1 and (x + z - 1) // 2 in S]
    long_rows = [r for r in rows if r[2] - r[0] >= B]
    idx = lambda s: (s + o) // B
    cnt = collections.Counter(idx(s) for s in A)
    per = collections.Counter()
    L = 0
    for x, y, z in long_rows:
        i, j, k = idx(x), idx(y), idx(z)
        if i < j < k and i + k == 2 * j:
            L += 1; per[(i, j, k)] += 1
    H = 0; trip = []
    occ = sorted(cnt)
    for a in range(len(occ)):
        for b in range(a + 1, len(occ)):
            i, j = occ[a], occ[b]; k = 2 * j - i
            if k in cnt:
                h = min(cnt[i] * cnt[j], cnt[i] * cnt[k], cnt[j] * cnt[k]); H += h
                trip.append(((i, j, k), (cnt[i], cnt[j], cnt[k]), h, per[(i, j, k)]))
    return L, H, len(long_rows), len(rows), trip
def run(name, caps, widths=(2, 3, 4, 6, 8, 12)):
    print('== %s: %d caps' % (name, len(caps)))
    for B in widths:
        ratios = []; best = (-1, None); surv = []
        for (N, A) in caps:
            for o in range(B):
                L, H, nl, nr, trip = analyse(A, B, o)
                if nl: surv.append(L / nl)
                if H > 0:
                    ratios.append(L / H)
                    if L / H > best[0]: best = (L / H, (N, A, o, L, H, nl, [t for t in trip if t[3] > 0]))
        if ratios:
            w = best[1]
            print('  B=%2d: %6d cap/offset cases with H>0; L/H max %.4f median %.4f; surviving share of long rows: mean %.3f median %.3f' % (
                B, len(ratios), best[0], statistics.median(ratios), statistics.mean(surv) if surv else float('nan'), statistics.median(surv) if surv else float('nan')))
            print('        witness N=%d A=%s offset %d: L=%d H=%d long rows %d; used triples (indices, counts c, min-product, rows): %s' % (w[0], w[1], w[2], w[3], w[4], w[5], w[6][:6]))
allcaps = [(N, A) for N in range(3, 61) for A in caps_by_N[N]]
run('all maximum caps of [0,N), 3 <= N <= 60', allcaps)
run('maximum caps of [0,N), 45 <= N <= 60', [(N, A) for (N, A) in allcaps if N >= 45])
dy = tuple(2 ** j - 1 for j in range(9))
print('dyadic nine-site example', dy, 'rounded rows:', sum(1 for x in dy for z in dy if x < z and (x + z) % 2 and (x + z - 1) // 2 in set(dy)))
run('dyadic nine-site example', [(256, dy)], widths=(2, 3, 4, 6, 8, 12, 16, 32, 64))
