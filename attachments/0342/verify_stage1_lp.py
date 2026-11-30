import collections
import json
import time
import numpy as np
from scipy.optimize import linprog


def is_peelable_greedy(pts):
    """Direct definition from START-HERE-GEMINI.md: repeatedly delete y not middle of any row."""
    S = set(tuple(p) for p in pts)
    while S:
        removed = None
        for y in S:
            is_mid = False
            for x in S:
                if x == y:
                    continue
                z = ((2 * y[0] - x[0]) % 7, (2 * y[1] - x[1]) % 7)
                if z != x and z in S:
                    is_mid = True
                    break
            if not is_mid:
                removed = y
                break
        if removed is None:
            return False
        S.remove(removed)
    return True


def is_peelable_lp(pts):
    """Lemma 10.1 characterization: exists h: F -> R with h(x) + h(z) - 2*h(y) >= 1 on every row."""
    pts = [tuple(p) for p in pts]
    idx = {p: i for i, p in enumerate(pts)}
    n = len(pts)
    if n <= 2:
        return True
    rows_ub = []
    b_ub = []
    for i, x in enumerate(pts):
        for k in range(i + 1, n):
            z = pts[k]
            sx = (x[0] + z[0]) % 7
            sy = (x[1] + z[1]) % 7
            y = ((4 * sx) % 7, (4 * sy) % 7)
            if y in idx:
                j = idx[y]
                row = [0.0] * n
                row[i] = -1.0
                row[k] = -1.0
                row[j] = 2.0
                rows_ub.append(row)
                b_ub.append(-1.0)
    if not rows_ub:
        return True
    c = np.zeros(n)
    res = linprog(c, A_ub=np.array(rows_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    return res.success


def main():
    t0 = time.time()
    for fname, expected_k in [("orbits_19.json", 19), ("orbits_18.json", 18)]:
        with open(fname, "r", encoding="utf-8") as f:
            data = json.load(f)
        stabs = dict(sorted(collections.Counter(r["stab"] for r in data).items()))
        total_sets = 0
        for rec in data:
            pts = rec["points"]
            assert len(pts) == expected_k
            assert len(set(tuple(p) for p in pts)) == expected_k
            assert is_peelable_greedy(pts)
            if expected_k == 19:
                assert is_peelable_lp(pts)
            total_sets += rec["orbit_size"]
        print(f"k={expected_k}: orbits={len(data)}, total_sets={total_sets}, stabs={stabs}")

    with open("orbits_19.json", "r", encoding="utf-8") as f:
        orb19 = json.load(f)
    ext_tested = 0
    for rec in orb19:
        pts = [tuple(p) for p in rec["points"]]
        pt_set = set(pts)
        for x in range(7):
            for y in range(7):
                if (x, y) not in pt_set:
                    ext = pts + [(x, y)]
                    assert not is_peelable_greedy(ext)
                    assert not is_peelable_lp(ext)
                    ext_tested += 1
    print(f"Verified all {ext_tested} one-point extensions of k=19 orbit reps are unpeelable (greedy + HiGHS LP).")

    with open("orbits_18.json", "r", encoding="utf-8") as f:
        orb18 = json.load(f)
    all49 = {(x, y) for x in range(7) for y in range(7)}
    ext_orbits = 0
    ext_sets = 0
    for r in orb18:
        s = {tuple(p) for p in r["points"]}
        if any(is_peelable_greedy(s | {q}) for q in all49 - s):
            ext_orbits += 1
            ext_sets += r["orbit_size"]
    tot18 = sum(r["orbit_size"] for r in orb18)
    print(f"k=18 extendable to 19: {ext_orbits} orbits ({ext_sets} sets); inclusion-maximal at 18: {len(orb18) - ext_orbits} orbits ({tot18 - ext_sets} sets)")
    print(f"Completed in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
