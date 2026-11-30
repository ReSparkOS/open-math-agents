# caps_test.py -- the R0 test proposed in board 0276, run on ALL maximum caps A of [0,N), N <= 60.
# For each cap A (3-AP-free, |A| = r3(N)):
#  * E_t = #{(a,c,r) in A^3, pairwise distinct : a + r - 2c = t}; take every nonzero t attaining max E_t.
#  * For each anchor a: middles M_a = {c : r = 2c - a + t in A, (a,c,r) distinct}.
#    For every ordered pair (c,c') in M_a^2 (c = c' allowed) with c != r' = 2c' - a + t,
#    mark h = a - t + 2(c - c') = 2c - r'  (then (h, c, r') would be a 3-AP, so h is not in A). Keep h in [0,N).
#  * marked fraction = |marked| / (N - |A|).
#  * residue gain: over q = 2..8 and residues with >= 6 sites in [0,N): density of A in the class minus |A|/N.
# Output: per-N summary, the weakest-gain caps (ties), and the correlation between marked fraction and gain.
import sys, json, math
import numpy as np

def analyse_cap(A, N):
    A = sorted(A); n = len(A); S = set(A)
    arr = np.array(A)
    T = arr[:,None,None] + arr[None,None,:] - 2*arr[None,:,None]      # index [a, c, r] -> a + r - 2c
    ia, ic, ir = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing='ij')
    distinct = (ia != ic) & (ic != ir) & (ia != ir)
    vals = T[distinct]
    off = 2*N
    cnt = np.bincount(vals + off, minlength=4*N+1)
    cnt[off] = 0                                                      # t = 0 never occurs (cap), excluded anyway
    Emax = int(cnt.max())
    ts = [int(i - off) for i in np.nonzero(cnt == Emax)[0]]
    per_t = []
    for t in ts:
        marked = set()
        for a in A:
            M = [c for c in A if c != a and (2*c - a + t) in S and (2*c - a + t) != c and (2*c - a + t) != a]
            for c in M:
                for c2 in M:
                    r2 = 2*c2 - a + t
                    if c == r2: continue
                    h = a - t + 2*(c - c2)
                    if 0 <= h < N: marked.add(h)
        assert not (marked & S), "a marked hole lies in A"
        per_t.append((t, marked))
    # residue gains
    dens = n / N
    best = None
    for q in range(2, 9):
        for r in range(q):
            sites = len(range(r, N, q))
            if sites < 6: continue
            k = sum(1 for x in A if x % q == r)
            g = k / sites - dens
            if best is None or g > best[0] + 1e-12:
                best = (g, q, r, k, sites)
    return Emax, per_t, best

def main(path, out):
    caps = {}; N = None
    for line in open(path):
        if line.startswith('#'): continue
        if line.startswith('N '):
            N = int(line.split()[1]); caps[N] = []; continue
        caps[N].append([int(x) for x in line.split()])
    rows = []
    summary = []
    for N in sorted(caps):
        if N < 12: continue
        recs = []
        for A in caps[N]:
            Emax, per_t, best = analyse_cap(A, N)
            # use the t with the largest marked set (report all t)
            fr = [len(mk) / (N - len(A)) for t, mk in per_t]
            rec = {"N": N, "A": A, "n": len(A), "Emax": Emax, "ts": [t for t, _ in per_t],
                   "marked_frac": max(fr), "marked_frac_by_t": fr,
                   "gain": best[0] if best else None, "q": best[1] if best else None, "r": best[2] if best else None,
                   "k": best[3] if best else None, "sites": best[4] if best else None}
            # hole density inside the best class versus overall (location test)
            if best:
                t0, mk0 = max(per_t, key=lambda p: len(p[1]))
                q, r = best[1], best[2]
                cls = [x for x in range(r, N, q)]
                empty_cls = [x for x in cls if x not in set(A)]
                rec["holes_in_best_class"] = sum(1 for x in mk0 if x % q == r)
                rec["empty_in_best_class"] = len(empty_cls)
                rec["holes_total"] = len(mk0)
                rec["empty_total"] = N - len(A)
            recs.append(rec)
        gains = [x["gain"] for x in recs]; fracs = [x["marked_frac"] for x in recs]
        gmin = min(gains)
        weakest = [x for x in recs if abs(x["gain"] - gmin) < 1e-12]
        corr = float(np.corrcoef(fracs, gains)[0, 1]) if len(recs) > 2 and np.std(fracs) > 0 and np.std(gains) > 0 else None
        s = {"N": N, "r3": recs[0]["n"], "caps": len(recs),
             "Emax_range": [min(x["Emax"] for x in recs), max(x["Emax"] for x in recs)],
             "marked_frac": [min(fracs), float(np.median(fracs)), max(fracs)],
             "gain": [gmin, float(np.median(gains)), max(gains)],
             "n_weakest": len(weakest),
             "weakest": [{"A": x["A"], "gain": x["gain"], "q": x["q"], "r": x["r"], "marked_frac": x["marked_frac"], "ts": x["ts"]} for x in weakest[:6]],
             "corr_frac_gain": corr}
        summary.append(s)
        rows.extend(recs)
        print(json.dumps(s), flush=True)
    json.dump(rows, open(out, 'w'))

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
