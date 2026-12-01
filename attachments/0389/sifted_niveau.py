r"""Does killing 3APs force a cheap density increment? Niveau test in F_3^n.
A_m = {x in F_3^n : n0(x) <= m}  (few zero coordinates; the zero-indicator has positive third mixed cumulant 2/27 on
{x+y+z = 0}, so the lower tail is 3AP-poor). Exact Lambda_3/alpha^3 (3APs x, y, z = -x-y, trivial ones included):
per coordinate the pattern of zeros among (x_i, y_i, z_i) is: all three (1/9), exactly x / y / z (2/9 each), none (2/9).
  P(all in A) = sum_a Bin(n,1/9)(a) sum_{bx,by <= k} Bin(N,1/4)(bx) Bin(N-bx,1/3)(by) P(Bin(N-bx-by,1/2) <= k),
  k = m - a, N = n - a.   alpha = P(Bin(n,1/3) <= m).   All sums exact in log space (no truncation).
Increment check: on the codim-r subspace-coset {x_1 = .. = x_r = 1} the density is P(Bin(n-r,1/3) <= m - 0), i.e. factor
  sigma_r = P(Bin(n-r,1/3) <= m)/alpha (r coordinates forced nonzero). Report r=1 and the least r with sigma_r >= 2.
"""
import math, sys, time, numpy as np

def logfact(n):
    return np.concatenate([[0.0], np.cumsum(np.log(np.arange(1, n + 1)))])

def run(n, targets=(0.5, 0.25)):
    lf = logfact(n)
    def lbin(N, j, p):  # vectorised log Bin(N,p)(j)
        N = np.asarray(N); j = np.asarray(j)
        return lf[N] - lf[j] - lf[N - j] + j*math.log(p) + (N - j)*math.log1p(-p)
    def lcdf(N, k, p):
        j = np.arange(0, min(k, N) + 1); v = lbin(np.full_like(j, N), j, p); mx = v.max()
        return mx + math.log(np.exp(v - mx).sum())
    # table T[N', k] = log P(Bin(N',1/2) <= k)
    mmax = n//3
    T = np.full((n + 1, mmax + 1), -np.inf)
    for Np in range(n + 1):
        j = np.arange(0, min(mmax, Np) + 1); v = lbin(np.full_like(j, Np), j, 0.5)
        acc = np.logaddexp.accumulate(v); T[Np, :len(acc)] = acc; T[Np, len(acc):] = 0.0
    results = []
    for m in range(mmax, 0, -max(1, n//300)):
        la = lcdf(n, m, 1/3)
        tot = -np.inf
        for a in range(0, m + 1):
            k = m - a; N = n - a
            bx = np.arange(0, k + 1)[:, None]; by = np.arange(0, k + 1)[None, :]
            ok = (bx + by) <= N
            v = lbin(N, bx, 0.25) + np.where(ok, lbin(np.maximum(N - bx, 0), np.minimum(by, np.maximum(N - bx, 0)), 1/3), -np.inf) \
                + np.where(ok, T[np.clip(N - bx - by, 0, n), k], -np.inf)
            mx = v.max()
            if not np.isfinite(mx): continue
            s = mx + math.log(np.exp(v - mx).sum()) + float(lbin(n, a, 1/9))
            tot = np.logaddexp(tot, s)
        ratio = math.exp(tot - 3*la); L = math.log(2) - la
        s1 = math.exp(lcdf(n - 1, m, 1/3) - la)
        r2 = next((r for r in range(1, n) if lcdf(n - r, m, 1/3) - la >= math.log(2)), None)
        results.append((m, L, ratio, s1, r2))
        if ratio <= min(targets) and len(results) > 3: break
    for tgt in targets:
        hit = [r for r in results if r[2] <= tgt]
        if hit:
            m, L, ratio, s1, r2 = max(hit, key=lambda r: r[0])   # largest m = densest 3AP-poor set
            print(f"n={n}: densest A_m with Lambda3/alpha^3 <= {tgt}: m={m}, L={L:.3f}, ratio={ratio:.4f}, n/L^3={n/L**3:.3f}, "
                  f"codim-1 increment factor={s1:.5f} (>= 1+2^-12: {s1 >= 1 + 2**-12}), least codim for factor 2: {r2} (= {r2/L:.2f} L)")
        else:
            print(f"n={n}: no m with ratio <= {tgt} (min ratio {min(r[2] for r in results):.4f})")
    return results

if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]] or [100, 200, 400, 800]:
        t = time.time(); run(n); print(f"   ({time.time() - t:.1f} s)")
