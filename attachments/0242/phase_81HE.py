import sys, time
sys.path.insert(0, '.')
from phase_test import best_phase, is_cap
E = [0, 1, 3, 7, 10, 15, 18, 22, 24]
def bt_caps(N, minsize):
    out = []
    def bt(x, cur, S):
        if len(cur) >= minsize: out.append(tuple(cur))
        for y in range(x, N):
            if len(cur) + (N - y) < minsize: break
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
                cur.append(y); S.add(y); bt(y + 1, cur, S); cur.pop(); S.discard(y)
    bt(0, [], set()); return out
H11 = [c for c in bt_caps(27, 11) if len(c) == 11]
print('maximum caps of [0,27):', len(H11), flush=True)
t0 = time.time()
for H in H11:
    A = [81 * h + e for h in H for e in E]
    assert is_cap(A)
    r = best_phase(A, 7)
    print('81H+E, H=%s: |A|=%d, active blocks %d, best class %d at J=%s, ratio %.4f, balanced everywhere %s [%.0fs]' % (
        H, r['size'], r['active_blocks'], r['best_class'], r['best_block'], r['ratio'], r['balanced_everywhere'], time.time() - t0), flush=True)
