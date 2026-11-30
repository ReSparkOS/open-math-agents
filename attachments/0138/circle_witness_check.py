"""Independent check of the cap-thickening witness in 0135/0136.
U = union over a in A of [2a/(4N), (2a+1)/(4N)) for a maximum progression-free A in {0..N-1}.
Lambda(U) = int_T |U ∩ (U+t) ∩ (U-t)| dt, computed EXACTLY: the integrand is piecewise linear in t with
breakpoints at multiples of 1/(2M), M = 4N, so the trapezoid rule on that grid is exact (no branch bookkeeping used).
Claims to test: Lambda(U) = r/(32 N^2), and N*mu - floor((N-1)^2/4)*Lambda >= (31/128) r."""
from fractions import Fraction as F
from itertools import combinations
import sys

def max_cap(N):
    best = []
    def ok(S, x):
        s = set(S)
        return not any((2 * b - x) in s for b in S if 2 * b - x >= 0) and not any(((x + a) % 2 == 0 and (x + a) // 2 in s) for a in S)
    def dfs(i, S):
        nonlocal best
        if len(S) + (N - i) <= len(best): return
        if i == N:
            if len(S) > len(best): best = S[:]
            return
        if ok(S, i): S.append(i); dfs(i + 1, S); S.pop()
        dfs(i + 1, S)
    dfs(0, []); return best

def intervals_shift(iv, t):
    out = []
    for lo, hi in iv:
        a, b = (lo + t) % 1, (hi + t) % 1
        if a < b or b == 0: out.append((a, b if b != 0 else F(1)))
        else: out += [(a, F(1)), (F(0), b)]
    return out

def meas_intersection(*ivs):
    # sweep over breakpoints: measure of points covered by all families (each family is a disjoint union)
    pts = sorted({0, 1} | {e for iv in ivs for (lo, hi) in iv for e in (lo, hi)})
    tot = F(0)
    for x0, x1 in zip(pts, pts[1:]):
        mid = (x0 + x1) / 2
        if all(any(lo <= mid < hi for lo, hi in iv) for iv in ivs): tot += x1 - x0
    return tot

def Lam(iv, M):
    step = F(1, 2 * M); vals = []
    for k in range(2 * M + 1):
        t = k * step
        vals.append(meas_intersection(iv, intervals_shift(iv, t), intervals_shift(iv, -t)))
    return sum((vals[k] + vals[k + 1]) / 2 * step for k in range(2 * M))

for N in range(1, int(sys.argv[1]) + 1):
    A = max_cap(N); r = len(A); M = 4 * N
    U = [(F(2 * a, M), F(2 * a + 1, M)) for a in A]
    mu = F(r, M); L = Lam(U, M); P = ((N - 1) ** 2) // 4
    val = N * mu - P * L
    print(f"N={N:2d} r3={r:2d} Lambda={L} (=r/(32N^2)? {L == F(r, 32 * N * N)})  N*mu-P*Lambda={val} >= 31r/128={F(31 * r, 128)}? {val >= F(31 * r, 128)}  ratio={float(val / r):.6f}")
