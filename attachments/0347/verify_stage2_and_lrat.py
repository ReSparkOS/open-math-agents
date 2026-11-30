import argparse
import json
import os
import time
import numpy as np
from scipy.optimize import linprog


def is_peelable_3layer_greedy(pts0, pts1, pts2):
    """Direct definition from START-HERE-GEMINI.md on G = (Z/7)^2 x Z/3."""
    S = set()
    for x, y in pts0:
        S.add((x, y, 0))
    for x, y in pts1:
        S.add((x, y, 1))
    for x, y in pts2:
        S.add((x, y, 2))

    while S:
        removed = None
        for q in S:
            qx, qy, qv = q
            is_mid = False
            for p in S:
                if p == q:
                    continue
                rx = (2 * qx - p[0]) % 7
                ry = (2 * qy - p[1]) % 7
                rv = (2 * qv - p[2]) % 3
                r = (rx, ry, rv)
                if r != p and r in S:
                    is_mid = True
                    break
            if not is_mid:
                removed = q
                break
        if removed is None:
            return False
        S.remove(removed)
    return True


def verify_3layer_lp(pts0, pts1, pts2):
    """Lemma 10.1 LP height check on G = (Z/7)^2 x Z/3 via SciPy HiGHS."""
    pts = [(x, y, 0) for x, y in pts0] + [(x, y, 1) for x, y in pts1] + [(x, y, 2) for x, y in pts2]
    idx = {p: i for i, p in enumerate(pts)}
    n = len(pts)
    rows_ub = []
    b_ub = []
    inv2_3 = {0: 0, 1: 2, 2: 1}
    for i in range(n):
        px, py, pv = pts[i]
        for k in range(i + 1, n):
            rx, ry, rv = pts[k]
            qx = (4 * (px + rx)) % 7
            qy = (4 * (py + ry)) % 7
            qv = inv2_3[(pv + rv) % 3]
            q = (qx, qy, qv)
            if q in idx:
                j = idx[q]
                row = [0.0] * n
                row[i] = -1.0
                row[k] = -1.0
                row[j] = 2.0
                rows_ub.append(row)
                b_ub.append(-1.0)
    if not rows_ub:
        return True, np.zeros(n)
    res = linprog(np.zeros(n), A_ub=np.array(rows_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    return res.success, (res.x if res.success else None)


def build_cnf_for_pair(pts0, pts1, exact_k2=18, rounds=56):
    """
    Build an unconditional propositional DIMACS CNF encoding over ALL 49 points of Layer 2:
      'There exists L2 subseteq (Z/7)^2 with |L2| == exact_k2 such that
       F = (L0 x {0}) u (L1 x {1}) u (L2 x {2}) empties within 56 parallel peeling steps.'
    By heredity of peelability, (exists peelable |L2| >= 18) <=> (exists peelable |L2| == 18),
    and any peelable set of size 19 + 19 + 18 = 56 removes >= 1 point per round, so 56 rounds is exact.
    """
    var_cnt = 0

    def new_var():
        nonlocal var_cnt
        var_cnt += 1
        return var_cnt

    x_var = {}
    for x in range(7):
        for y in range(7):
            x_var[(x, y)] = new_var()

    l0_set = set(tuple(p) for p in pts0)
    l1_set = set(tuple(p) for p in pts1)
    g_pts = [(x, y, 0) for (x, y) in sorted(l0_set)] + \
            [(x, y, 1) for (x, y) in sorted(l1_set)] + \
            [(x, y, 2) for x in range(7) for y in range(7)]
    g_set = set(g_pts)

    rows_by_mid = {u: [] for u in g_pts}
    for i, a in enumerate(g_pts):
        for j in range(i + 1, len(g_pts)):
            b = g_pts[j]
            ux = (4 * (a[0] + b[0])) % 7
            uy = (4 * (a[1] + b[1])) % 7
            uv = ((a[2] + b[2]) * 2) % 3
            u = (ux, uy, uv)
            if u in g_set:
                rows_by_mid[u].append((a, b))

    s_var = {}
    for t in range(rounds + 1):
        for u in g_pts:
            s_var[(u, t)] = new_var()

    clauses = []

    for u in g_pts:
        if u[2] in (0, 1):
            clauses.append([s_var[(u, 0)]])
        else:
            clauses.append([-x_var[(u[0], u[1])], s_var[(u, 0)]])

    for t in range(rounds):
        for u in g_pts:
            su_t = s_var[(u, t)]
            su_next = s_var[(u, t + 1)]
            for a, b in rows_by_mid[u]:
                clauses.append([-s_var[(a, t)], -su_t, -s_var[(b, t)], su_next])

    for u in g_pts:
        clauses.append([-s_var[(u, rounds)]])

    # Arc-consistent sequential counter for sum_{i=1..49} x_i >= K
    xs = [x_var[(x, y)] for x in range(7) for y in range(7)]
    n = len(xs)
    K = exact_k2
    r_var = {}
    for i in range(1, n + 1):
        for k in range(1, K + 1):
            r_var[(i, k)] = new_var()

    clauses.append([-r_var[(1, 1)], xs[0]])
    for k in range(2, K + 1):
        clauses.append([-r_var[(1, k)]])

    for i in range(2, n + 1):
        xi = xs[i - 1]
        clauses.append([-r_var[(i, 1)], r_var[(i - 1, 1)], xi])
        for k in range(2, K + 1):
            clauses.append([-r_var[(i, k)], r_var[(i - 1, k)], xi])
            clauses.append([-r_var[(i, k)], r_var[(i - 1, k - 1)]])

    clauses.append([r_var[(n, K)]])

    # Sequential counter for sum_{i=1..49} x_i <= K
    f_var = {}
    for i in range(1, n + 1):
        for k in range(1, K + 1):
            f_var[(i, k)] = new_var()
    clauses.append([-xs[0], f_var[(1, 1)]])
    for i in range(2, n + 1):
        xi = xs[i - 1]
        clauses.append([-xi, f_var[(i, 1)]])
        clauses.append([-f_var[(i - 1, 1)], f_var[(i, 1)]])
        for k in range(2, K + 1):
            clauses.append([-f_var[(i - 1, k)], f_var[(i, k)]])
            clauses.append([-f_var[(i - 1, k - 1)], -xi, f_var[(i, k)]])
        clauses.append([-f_var[(i - 1, K)], -xi])

    return var_cnt, clauses, x_var


class FastRUPChecker:
    """Domain-blind 2-watched-literal Reverse Unit Propagation (DRAT/RUP) proof verifier."""
    def __init__(self, num_vars, init_clauses):
        self.num_vars = num_vars
        self.clauses = [list(c) for c in init_clauses]
        self.watches = [[] for _ in range(2 * (num_vars + 1))]
        self.units = []
        self.unsat = False
        for cid, c in enumerate(self.clauses):
            self._attach_clause(cid, c)

    def _lit_idx(self, lit):
        return lit + self.num_vars + 1

    def _attach_clause(self, cid, c):
        if len(c) == 0:
            self.unsat = True
        elif len(c) == 1:
            self.units.append(c[0])
        else:
            self.watches[self._lit_idx(c[0])].append(cid)
            self.watches[self._lit_idx(c[1])].append(cid)

    def check_and_add_rup(self, lemma):
        if self.unsat:
            return True
        val = [0] * (self.num_vars + 1)
        queue = []

        def assign(lit):
            v = abs(lit)
            want = 1 if lit > 0 else -1
            cur = val[v]
            if cur == -want:
                return False
            if cur == 0:
                val[v] = want
                queue.append(lit)
            return True

        for u in self.units:
            if not assign(u):
                self._record(lemma)
                return True
        for lit in lemma:
            if not assign(-lit):
                self._record(lemma)
                return True

        q_head = 0
        conflict = False
        while q_head < len(queue) and not conflict:
            p = queue[q_head]
            q_head += 1
            false_lit = -p
            w_list = self.watches[self._lit_idx(false_lit)]
            i = 0
            while i < len(w_list):
                cid = w_list[i]
                c = self.clauses[cid]
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                v0 = val[abs(c[0])]
                if (c[0] > 0 and v0 == 1) or (c[0] < 0 and v0 == -1):
                    i += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    vk = val[abs(lk)]
                    if not ((lk > 0 and vk == -1) or (lk < 0 and vk == 1)):
                        c[1], c[k] = c[k], c[1]
                        self.watches[self._lit_idx(c[1])].append(cid)
                        w_list[i] = w_list[-1]
                        w_list.pop()
                        moved = True
                        break
                if not moved:
                    if not assign(c[0]):
                        conflict = True
                        break
                    i += 1

        if not conflict:
            raise AssertionError(f"RUP check FAILED for lemma {lemma}!")
        self._record(lemma)
        return True

    def _record(self, lemma):
        cid = len(self.clauses)
        c = list(lemma)
        self.clauses.append(c)
        self._attach_clause(cid, c)


def certify_pair_rup(pts0, pts1, cnf_out=None, drat_out=None):
    num_vars, clauses, x_var = build_cnf_for_pair(pts0, pts1, exact_k2=18, rounds=56)
    checker = FastRUPChecker(num_vars, clauses)
    proof_lemmas = []

    surv_pts = []
    for x in range(7):
        for y in range(7):
            if not is_peelable_3layer_greedy(pts0, pts1, [(x, y)]):
                lemma = [-x_var[(x, y)]]
                checker.check_and_add_rup(lemma)
                proof_lemmas.append(lemma)
            else:
                surv_pts.append((x, y))

    adj = {p: set() for p in surv_pts}
    for i in range(len(surv_pts)):
        for j in range(i + 1, len(surv_pts)):
            p1, p2 = surv_pts[i], surv_pts[j]
            if not is_peelable_3layer_greedy(pts0, pts1, [p1, p2]):
                lemma = [-x_var[p1], -x_var[p2]]
                checker.check_and_add_rup(lemma)
                proof_lemmas.append(lemma)
            else:
                adj[p1].add(p2)
                adj[p2].add(p1)

    active = set(surv_pts)
    changed = True
    while changed and len(active) >= 18:
        changed = False
        for p in sorted(active):
            if len(adj[p] & active) < 17:
                lemma = [-x_var[p]]
                checker.check_and_add_rup(lemma)
                proof_lemmas.append(lemma)
                active.remove(p)
                changed = True
                break

    checker.check_and_add_rup([])
    proof_lemmas.append([])
    assert checker.unsat

    if cnf_out:
        with open(cnf_out, "w", encoding="utf-8") as f:
            f.write(f"p cnf {num_vars} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(str(x) for x in c) + " 0\n")
    if drat_out:
        with open(drat_out, "w", encoding="utf-8") as f:
            for c in proof_lemmas:
                f.write((" ".join(str(x) for x in c) + " 0\n").lstrip())

    return num_vars, len(clauses), len(proof_lemmas)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-drat", type=str, default=None, help="Optional directory to emit .cnf and .drat files")
    args = parser.parse_args()

    t0 = time.time()
    w = json.load(open("witness_54.json", encoding="utf-8"))
    assert len(w["layer0"]) + len(w["layer1"]) + len(w["layer2"]) == 54
    assert is_peelable_3layer_greedy(w["layer0"], w["layer1"], w["layer2"])
    ok_lp, h = verify_3layer_lp(w["layer0"], w["layer1"], w["layer2"])
    assert ok_lp
    print(f"1. Positive control 54-point witness {w['sizes']} verified (greedy peeling + Lemma 10.1 HiGHS LP, max h={max(h):.1f}).")

    misses = json.load(open("near_misses_52.json", encoding="utf-8"))
    assert len(misses) == 52
    if args.write_drat:
        os.makedirs(args.write_drat, exist_ok=True)

    total_lemmas = 0
    for idx, rec in enumerate(misses):
        cnf_p = os.path.join(args.write_drat, f"pair_{idx:02d}.cnf") if args.write_drat else None
        drat_p = os.path.join(args.write_drat, f"pair_{idx:02d}.drat") if args.write_drat else None
        nv, nc, nl = certify_pair_rup(rec["pts0"], rec["pts1"], cnf_p, drat_p)
        total_lemmas += nl
        if idx == 0 or (idx + 1) % 10 == 0 or idx + 1 == len(misses):
            print(f"   [{idx+1:2d}/52] orb=({rec['orb_i']:2d},{rec['orb_j']:2d}): CNF({nv} vars, {nc} clauses) -> DRAT/RUP UNSAT ({nl} lemmas) VERIFIED")

    print(f"2. All 52 near-miss pairs certified UNSAT via 49-point Layer-2 DIMACS CNF + independent RUP checker ({total_lemmas} RUP lemmas, {time.time() - t0:.2f}s).")


if __name__ == "__main__":
    main()
