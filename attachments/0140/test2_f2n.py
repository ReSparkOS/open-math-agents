"""Pilot of ChatGPT's Test 2 (board 0137) in the finite-field model G = F_2^n.
f = mu_A o mu_A (mean 1).  sigma = ||f||_p for the smallest even p with ||f||_p >= 1 + 2^-3.
S = {f >= (1-2^-7) sigma}.  Sifting (Raghavan Lemma 3.3 / BS Lemma 10, finite-field form): A(s) = intersection of A+s_j.
Iterate while energy <f, mu_A1 o mu_A1> > 2*sigma (re-sift relative to the current set with p = 1, new level = its energy).
Test 2: E = A2 (= A1 here), eps = 1 - success, K = {x : P_{e in E}[x+e in S] >= 1 - 2 eps}.
Report log2(|S|/|K|) against L*log2(sigma) with L = log2(2/alpha) (pilot constant C = 1), the original log2(|S|/|A1|),
and the energies <f, mu_K o mu_K>, <f, mu_E o mu_E> against 2 sigma."""
import numpy as np, math, sys, time

def fwht(v):
    a = np.asarray(v, dtype=np.float64).copy(); n = a.size; h = 1
    while h < n:
        a = a.reshape(-1, 2, h); x = a[:, 0, :].copy(); y = a[:, 1, :].copy()
        a[:, 0, :] = x + y; a[:, 1, :] = x - y; a = a.reshape(n); h *= 2
    return a

def xconv(u, v):            # (u * v)(x) = sum_y u(y) v(x xor y)
    return fwht(fwht(u) * fwht(v)) / u.size

def autocorr(ind):          # sum_y 1(y) 1(y xor x)
    w = fwht(ind.astype(np.float64)); return fwht(w * w) / ind.size

def pnorm(f, p): return float(np.mean(f ** p) ** (1.0 / p))

def pair_stats(ind, S, f):
    k = int(ind.sum()); c = np.rint(autocorr(ind))
    return k, float((c * S).sum() / k ** 2), float((c * f).sum() / k ** 2)

def best_sift(A, C, S, f, p, samples, floor, rng, idx):
    """sample shift tuples; return (size, success, energy, set) of the largest set with success >= 1-2^-7"""
    best = None; N = A.size
    for _ in range(samples):
        cur = C.copy()
        for _j in range(p):
            s = int(rng.integers(N)); cur &= A[idx ^ s]
            if cur.sum() < floor: break
        k = int(cur.sum())
        if k < floor: continue
        if best is not None and k <= best[0]: continue
        k, succ, en = pair_stats(cur, S, f)
        if succ >= 1 - 2 ** -7: best = (k, succ, en, cur)
    return best

def run(name, A, samples, rng, pmax=16, log=print):
    N = A.size; idx = np.arange(N, dtype=np.int64); a = int(A.sum()); alpha = a / N; L = math.log2(2 / alpha)
    f = autocorr(A) * N / a ** 2
    p = next((q for q in range(2, pmax + 1, 2) if pnorm(f, q) >= 1.125), None)
    if p is None:
        log(f"{name}: alpha={alpha:.4g} L={L:.2f}: ||f||_p < 9/8 for all even p <= {pmax}; hypothesis fails, skipped"); return
    sigma = pnorm(f, p); S = f >= (1 - 2 ** -7) * sigma
    floor = max(8, int(0.25 * alpha ** (2 * p) * sigma ** (2 * p) * N))
    res = best_sift(A, np.ones(N, dtype=bool), S, f, p, samples, floor, rng, idx)
    if res is None:
        log(f"{name}: alpha={alpha:.4g} L={L:.2f} p={p} sigma={sigma:.3f}: no sifted set >= floor {floor} with success >= 1-2^-7 in {samples} samples"); return
    k, succ, en, A1 = res; stages = 1; sig = sigma; Sc = S
    while en > 2 * sig and stages < 12:           # Lemma 3.3 iteration: new level = current energy
        sig = en; Sc = f >= (1 - 2 ** -7) * sig
        nxt = best_sift(A, A1, Sc, f, 1, samples, max(8, int(k * alpha ** 2)), rng, idx)
        if nxt is None: break
        k, succ, en, A1 = nxt; stages += 1
    E = A1; eps = 1 - succ
    g = xconv(Sc.astype(np.float64), E.astype(np.float64)) / k
    K = g >= 1 - 2 * eps - 1e-9
    kk, _, enK = pair_stats(K, Sc, f)
    sS = int(Sc.sum())
    near_trivial = k <= 32
    log(f"{name}: alpha={alpha:.4g} L={L:.2f} p={p} sigma={sig:.3f} stages={stages} |S|={sS} |A1|={k} |K|={kk} "
        f"log2|S|/|A1|={math.log2(sS / k):.2f} log2|S|/|K|={math.log2(sS / kk):.2f} vs L*log2(sigma)={L * math.log2(sig):.2f} "
        f"| energy E={en:.3f} K={enK:.3f} vs 2sigma={2 * sig:.3f} | eps={eps:.4f}{'  [near-trivial: tiny A1]' if near_trivial else ''}"
        f"{'  [LOW GAIN]' if 9 / 8 <= sig <= 2 else ''}")

if __name__ == '__main__':
    n = int(sys.argv[1]); samples = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = np.random.default_rng(seed); N = 1 << n; idx = np.arange(N, dtype=np.int64)
    pop = np.array([bin(i).count('1') for i in range(N)], dtype=np.int64) if n <= 22 else None
    fams = []
    for t in (n // 2 - 2, n // 2 - 3, n // 2 - 4):                       # Hamming balls
        fams.append((f"ball n={n} t={t}", pop <= t))
    blk = np.ones(N, dtype=bool)                                          # no 2-bit block equal to 11
    for j in range(0, n, 2): blk &= ((idx >> j) & 3) != 3
    fams.append((f"product(no 11 block) n={n}", blk))
    for d, rho in ((3, 0.02), (4, 0.03), (5, 0.01)):                     # planted subspace plus noise
        W = (idx >> (n - d)) == 0
        fams.append((f"planted codim{d}+noise{rho}", W | (rng.random(N) < rho)))
    for al in (0.12, 0.05):
        fams.append((f"random alpha={al}", rng.random(N) < al))
    for name, A in fams:
        t0 = time.time(); run(name, A, samples, rng); print(f"   [{time.time() - t0:.0f}s]", flush=True)
