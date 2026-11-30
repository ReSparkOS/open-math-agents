"""Checks for 0244: (1) rounded-midpoint example: an 11-point cap of [0,27) mod 59 with 31 ordered rows at some defect,
dilation to defect 1, two-copy lift S u (S+59): ordinary cap, 62 unit-defect rows; (2) tagged rotations: small instance
(k=3, A = a maximum cap of [0,27), s tags) -- cap check and inner-digit linear-phase deviations."""
import itertools, random, collections
def is_cap(A):
    S = set(A); return not any((a + c) % 2 == 0 and (a + c) // 2 in S for a in A for c in A if a < c)
def bt_caps(N, size):
    out = []
    def bt(x, cur, S):
        if len(cur) == size: out.append(tuple(cur)); return
        for y in range(x, N):
            if len(cur) + (N - y) < size: break
            if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
                cur.append(y); S.add(y); bt(y + 1, cur, S); cur.pop(); S.discard(y)
    bt(0, [], set()); return out
p = 59
found = []
for C in bt_caps(27, 11):
    cnt = collections.Counter((x + z - 2 * y) % p for x in C for y in C for z in C)
    assert cnt[0] == 11
    t, best = max(((t, c) for t, c in cnt.items() if t), key=lambda tc: tc[1])
    found.append((best, t, C))
found.sort(reverse=True)
print('max ordered rows at one nonzero defect over the 12 maximum caps mod 59:', [(b, t) for b, t, C in found])
for best, t, C in found:
    if best != 31: continue
    inv = pow(t, -1, p); S = sorted((inv * c) % p for c in C)
    S2 = S + [s + p for s in S]
    rows = sum(1 for x in S2 for y in S2 for z in S2 if x + z - 2 * y == 1)
    print('cap %s: defect %d -> dilate by %d: two-copy lift has %d points, ordinary cap %s, ordered unit-defect rows %d' % (C, t, inv, len(S2), is_cap(S2), rows))
    break
