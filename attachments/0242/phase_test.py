"""Adaptive digit-phase test for an ordinary cap A in [0, 3^n) (digits low first), my own code:
for every block J (|J| >= 2): all F_3-lines inside fibres (outside digits fixed), F(t) = #lines aligned by the carryless
shift t on J, S0(xi) = sum_{xi.t = 0} F(t) (Re F^(xi) is an increasing function of S0), all minimizing xi != 0,
phase classes x -> xi.x_J mod 3.  Returns the best class count over active blocks and minimizing frequencies."""
import itertools, numpy as np
def digits_matrix(A, n): return np.array([[(a // 3 ** i) % 3 for i in range(n)] for a in A], dtype=np.int64)
_cache = {}
def grid(k):
    if k not in _cache:
        T = np.array(list(itertools.product(range(3), repeat=k)), dtype=np.int64)
        M = ((T @ T.T) % 3 == 0)                       # M[xi, t] : xi.t = 0
        _cache[k] = (T, M)
    return _cache[k]
def is_cap(A):
    S = set(A)
    return not any((a + c) % 2 == 0 and (a + c) // 2 in S for a in A for c in A if a < c)
def best_phase(A, n, blocks=None, detail=False):
    A = sorted(A); Dg = digits_matrix(A, n); m = len(A)
    best = (0, None); actives = 0; balanced_all = True; per = []
    blocks = blocks or [J for k in range(2, n + 1) for J in itertools.combinations(range(n), k)]
    for J in blocks:
        J = list(J); k = len(J); out = [i for i in range(n) if i not in J]
        key = {}
        for idx in range(m): key.setdefault(tuple(Dg[idx, out]), []).append(idx)
        T, M = grid(k)
        F = np.zeros(len(T), dtype=np.int64); nl = 0
        for f, members in key.items():
            if len(members) < 3: continue
            pts = {tuple(Dg[i, J]): i for i in members}
            P = list(pts)
            for a_i in range(len(P)):
                for b_i in range(a_i + 1, len(P)):
                    a = np.array(P[a_i]); b = np.array(P[b_i]); c = tuple(((-a - b) % 3).tolist())
                    if c not in pts or pts[c] < max(pts[P[a_i]], pts[P[b_i]]): continue      # count each line once
                    nl += 1
                    d = (b - a) % 3; I = np.nonzero(d)[0]
                    ok = np.zeros(len(T), bool)
                    for s in range(3):
                        ok |= np.all((T[:, I] - (1 - a[I]) - s * d[I]) % 3 == 0, axis=1)
                    F += ok
        if nl == 0: continue
        actives += 1
        S0 = M.astype(np.int64) @ F
        S0[0] = np.iinfo(np.int64).max                    # exclude xi = 0
        mins = np.nonzero(S0 == S0.min())[0]
        cls_best = 0
        for xi in mins:
            ph = (Dg[:, J] @ T[xi]) % 3
            cnt = np.bincount(ph, minlength=3)
            cls_best = max(cls_best, int(cnt.max()))
            if cnt.max() != cnt.min(): balanced_all = False
        if detail: per.append((tuple(J), nl, len(mins), cls_best))
        if cls_best > best[0]: best = (cls_best, tuple(J))
    return {'size': m, 'active_blocks': actives, 'best_class': best[0], 'best_block': best[1], 'ratio': best[0] / (m / 3) if m else 0,
            'balanced_everywhere': balanced_all and actives > 0, 'per': per}
