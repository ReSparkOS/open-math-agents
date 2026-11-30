"""0241 request: for the winning class of the adaptive digit test, record |supp xi|, the exact class masses, and a
genuine ordinary progression inside the class: with m = max(J) + 1, every residue class x = r (mod 3^m) is an AP of
difference 3^m and length 3^(n-m) whose members share the J digits, hence lie in one phase class.  Report the best
such AP inside the winning class: its length and its A-density relative to the global density |A|/3^n."""
import sys, itertools, random, time, collections
import numpy as np
sys.path.insert(0, '.')
from phase_test import digits_matrix, grid, is_cap
def detail(A, n):
    A = sorted(A); Dg = digits_matrix(A, n); m_ = len(A); glob = m_ / 3 ** n
    best = None
    for k in range(2, n + 1):
        for J in itertools.combinations(range(n), k):
            J = list(J); out = [i for i in range(n) if i not in J]
            key = {}
            for idx in range(m_): key.setdefault(tuple(Dg[idx, out]), []).append(idx)
            T, M = grid(k); F = np.zeros(len(T), dtype=np.int64); nl = 0
            for f, members in key.items():
                if len(members) < 3: continue
                pts = {tuple(Dg[i, J]): i for i in members}; P = list(pts)
                for ai in range(len(P)):
                    for bi in range(ai + 1, len(P)):
                        a = np.array(P[ai]); b = np.array(P[bi]); c = tuple(((-a - b) % 3).tolist())
                        if c not in pts or pts[c] < max(pts[P[ai]], pts[P[bi]]): continue
                        nl += 1; d = (b - a) % 3; I = np.nonzero(d)[0]; ok = np.zeros(len(T), bool)
                        for s in range(3): ok |= np.all((T[:, I] - (1 - a[I]) - s * d[I]) % 3 == 0, axis=1)
                        F += ok
            if nl == 0: continue
            S0 = M.astype(np.int64) @ F; S0[0] = np.iinfo(np.int64).max
            for xi in np.nonzero(S0 == S0.min())[0]:
                ph = (Dg[:, J] @ T[xi]) % 3; cnt = np.bincount(ph, minlength=3); cstar = int(np.argmax(cnt))
                # genuine APs inside the class: for a run W = [a, a+b) of consecutive digits outside J, fixing all digits
                # outside W gives the AP {x0 + k 3^a : k < 3^b} (no carries leave W), constant on J, so inside one class
                Js = set(J); runs = []; a0 = None
                for i in range(n + 1):
                    if i < n and i not in Js:
                        if a0 is None: a0 = i
                    elif a0 is not None: runs.append((a0, i - a0)); a0 = None
                L, apbest = 1, 1.0 / glob
                inclass = [idx for idx in range(m_) if ph[idx] == cstar]
                for (a, b) in runs:
                    grp = collections.Counter(tuple(int(Dg[idx, i]) for i in range(n) if not (a <= i < a + b)) for idx in inclass)
                    dens = max(grp.values()) / 3 ** b
                    if 3 ** b > L or (3 ** b == L and dens / glob > apbest): L, apbest = 3 ** b, dens / glob
                cand = (int(cnt.max()), L, apbest, tuple(J), tuple(int(v) for v in T[xi]), int(np.count_nonzero(T[xi])), tuple(int(v) for v in cnt))
                if best is None or cand[:3] > best[:3]: best = cand
    return m_, best
def show(name, A, n):
    size, b = detail(A, n)
    cls, L, aprel, J, xi, supp, cnt = b
    print('%-34s |A|=%3d n=%d: winning block %s xi=%s (uses %d digits), class masses %s (best %.3f x |A|/3); longest AP inside the class: length %d, best density on it %.3f x global' % (
        name, size, n, J, xi, supp, cnt, cls / (size / 3), L, aprel), flush=True)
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
for H in H11[:4]: show('max 11-cap %s' % (H[:4],), list(H), 3)
for H in H11[:4]: show('81H+E, H=%s..' % (H[:4],), [81 * h + e for h in H for e in E], 7)
def greedy(N, rng):
    order = list(range(N)); rng.shuffle(order); S = set()
    for y in order:
        if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) and not (0 <= 2 * y - a < N and (2 * y - a) in S) and not (0 <= 2 * a - y < N and (2 * a - y) in S) for a in S):
            S.add(y)
    return sorted(S)
rng = random.Random(3)
for n, tries in ((4, 400), (5, 150), (6, 40)):
    cands = sorted((greedy(3 ** n, rng) for _ in range(tries)), key=len, reverse=True)[:3]
    for A in cands: show('random maximal cap', A, n)
