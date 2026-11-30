"""Independent census for 0239 (my own code; definitions from Fourier-phases-of-ternary-line-alignments.md and
Strongest-digit-phase-and-ordinary-density.md).  Ordinary caps A in [0,27), digits low first.
For every block J (|J| >= 2) and every F_3-line a + <d> of F_3^J lying inside a fibre of A (outside digits fixed):
  F(t) = #lines whose shifted copy has a site with digit 1 on all of supp d   (t in F_3^J, carryless on J).
Re F^(xi) is minimized over xi != 0 (exactly: 2*3^k Re F^(xi) = 3*sum_{xi.t=0} F(t) - sum_t F(t)).
Phase classes of a minimizing xi: x -> xi . x_J mod 3.  Block J is active if it has a line."""
import itertools, collections, sys
def digits(x): return (x % 3, (x // 3) % 3, x // 9)
N = 27
caps = []
def bt(x, cur, S):
    if len(cur) >= 9: caps.append(tuple(cur))
    for y in range(x, N):
        if len(cur) + (N - y) < 9: break
        if all(not ((a + y) % 2 == 0 and (a + y) // 2 in S) for a in cur):
            cur.append(y); S.add(y); bt(y + 1, cur, S); cur.pop(); S.discard(y)
bt(0, [], set())
blocks = [(0, 1), (0, 2), (1, 2), (0, 1, 2)]
def lines_of(J):
    k = len(J); pts = list(itertools.product(range(3), repeat=k)); out = set()
    for a in pts:
        for d in pts:
            if any(d):
                L = frozenset(tuple((a[i] + s * d[i]) % 3 for i in range(k)) for s in range(3))
                out.add((L, d))
    # canonical: one entry per (point set); keep d up to sign via the set itself
    seen = {}; 
    for L, d in out:
        if L not in seen: seen[L] = d
    return list(seen.items())
LINES = {J: lines_of(J) for J in blocks}
def analyse(A):
    S = set(A); res = []
    D = {x: digits(x) for x in A}
    for J in blocks:
        k = len(J); out = [i for i in range(3) if i not in J]
        fib = collections.defaultdict(set)
        for x in A: fib[tuple(D[x][i] for i in out)].add(tuple(D[x][i] for i in J))
        F = collections.Counter(); nl = 0
        for f, pts in fib.items():
            for L, d in LINES[J]:
                if L <= pts:
                    nl += 1
                    I = [i for i in range(k) if d[i]]
                    a = next(iter(L))
                    # t aligns the line iff t_I in (1 - a_I) + <d_I>; t free outside I
                    for t in itertools.product(range(3), repeat=k):
                        if any(all((t[i] - (1 - a[i]) - s * d[i]) % 3 == 0 for i in I) for s in range(3)):
                            F[t] += 1
        if nl == 0: continue
        tot = sum(F.values())
        xis = [xi for xi in itertools.product(range(3), repeat=k) if any(xi)]
        S0 = {xi: sum(v for t, v in F.items() if sum(a * b for a, b in zip(xi, t)) % 3 == 0) for xi in xis}
        m = min(S0.values()); mins = [xi for xi in xis if S0[xi] == m]
        cls = []
        for xi in mins:
            c = collections.Counter(sum(a * D[x][J[i]] for i, a in enumerate(xi)) % 3 for x in A)
            cls.append(tuple(sorted((c[0], c[1], c[2]), reverse=True)))
        res.append((J, nl, (3 * m - tot) / (2 * 3 ** k), mins, cls))
    return res
stats = collections.defaultdict(collections.Counter)
examples = {}
for A in caps:
    r = analyse(A); size = len(A)
    if not r: stats[size]['no active block'] += 1; continue
    allbal = all(c == (size // 3,) * 3 for (_, _, _, _, cls) in r for c in cls) if size % 3 == 0 else False
    big = max(max(c) for (_, _, _, _, cls) in r for c in cls)
    stats[size]['active'] += 1
    if allbal: stats[size]['balanced at every minimizing frequency on every active block'] += 1; examples.setdefault(size, []).append(A)
    stats[size]['best class >= %d' % big] += 1
for size in sorted(stats):
    print('size %d: %s' % (size, dict(sorted(stats[size].items()))))
E = (0, 1, 3, 7, 10, 15, 18, 22, 24)
print('E = %s: %s' % (E, [(J, nl, round(v, 6), mins, cls) for (J, nl, v, mins, cls) in analyse(E)]))
print('E among the balanced 9-caps: %s ; first balanced examples: %s' % (E in examples.get(9, []), examples.get(9, [])[:6]))
for A in [A for A in caps if len(A) == 11]:
    r = analyse(A)
    print('  11-cap %s: best class %d ; per block (J, lines, min ReF^, classes): %s' % (A, max(max(c) for (_, _, _, _, cls) in r for c in cls), [(J, nl, round(v, 4), sorted(set(cls))) for (J, nl, v, mins, cls) in r]))
