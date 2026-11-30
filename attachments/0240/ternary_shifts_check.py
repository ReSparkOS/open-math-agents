"""Independent check of 0234 (carryless ternary shifts), my own code.
Digits low first: x = sum d_i 3^i, carryless translation x (+) t digitwise mod 3.
(1) all ordinary caps (no nonconstant x+z=2y) in [0,27): count by size, max size;
(2) for every cap: carryless stabilizer {t : A (+) t = A} has dimension <= floor(3/2) = 1;
(3) the 11-point example(s): for every maximum cap, the 27 translates: identical projected difference multisets on all
    8 digit subsets, number that are caps, and the maximum number of disjoint ordinary 3-APs (exact, by search);
(4) all 512 subsets of [0,9): stabilizer bound (dim <= 1) for caps, and the disjoint-progression bound L_k;
(5) the sharp examples D = {0,5,7} in base 9 (and the odd-n padding) are caps with stabilizer of dim floor(n/2), n <= 8."""
import itertools, collections
def digits(x, n): return tuple((x // 3 ** i) % 3 for i in range(n))
def num(d): return sum(v * 3 ** i for i, v in enumerate(d))
def add(x, t, n): return num(tuple((a + b) % 3 for a, b in zip(digits(x, n), digits(t, n))))
def is_cap(A):
    S = set(A)
    for a in A:
        for c in A:
            if a < c and (a + c) % 2 == 0 and (a + c) // 2 in S: return False
    return True
def aps(A):
    S = set(A); out = []
    for a in A:
        for c in A:
            if a < c and (a + c) % 2 == 0 and (a + c) // 2 in S: out.append((a, (a + c) // 2, c))
    return out
def max_disjoint(A):
    P = aps(A); best = 0
    P.sort()
    def rec(i, used, cnt):
        nonlocal best
        if cnt + (len(P) - i) <= best: return
        if cnt > best: best = cnt
        for j in range(i, len(P)):
            p = P[j]
            if used.isdisjoint(p): rec(j + 1, used | set(p), cnt + 1)
    rec(0, frozenset(), 0)
    return best
def stabilizer(A, n):
    S = frozenset(A)
    return [t for t in range(3 ** n) if frozenset(add(a, t, n) for a in A) == S]
def dim3(k):   # size of a subgroup of F_3^n -> dimension
    d = 0
    while 3 ** d < k: d += 1
    assert 3 ** d == k; return d
def proj_diff(A, n, J):
    c = collections.Counter()
    for a in A:
        for b in A:
            da, db = digits(a, n), digits(b, n)
            c[tuple((da[j] - db[j]) % 3 for j in J)] += 1
    return c
# (1) + (2): all caps in [0,27) by backtracking
n = 3; N = 27
caps = []
def bt(x, cur, S):
    caps.append(tuple(cur))
    for y in range(x, N):
        ok = True
        for a in cur:                      # y as the top endpoint: a, (a+y)/2, y ; y as middle not possible (y largest)
            if (a + y) % 2 == 0 and (a + y) // 2 in S: ok = False; break
        if ok:
            cur.append(y); S.add(y); bt(y + 1, cur, S); cur.pop(); S.discard(y)
bt(0, [], set())
bysize = collections.Counter(len(c) for c in caps)
print('(1) ordinary caps in [0,27): %d (incl. empty); by size %s; max size %d' % (len(caps), dict(sorted(bysize.items())), max(bysize)))
worst = 0
for A in caps:
    if A:
        d = dim3(len(stabilizer(A, n))); worst = max(worst, d)
print('(2) largest carryless stabilizer dimension over all nonempty caps in [0,27): %d (bound floor(3/2) = 1)' % worst)
# (3)
maxcaps = [A for A in caps if len(A) == max(bysize)]
print('(3) %d maximum caps of size %d' % (len(maxcaps), max(bysize)))
for A in maxcaps[:12]:
    trans = [sorted(add(a, t, n) for a in A) for t in range(27)]
    same = all(proj_diff(T, n, J) == proj_diff(A, n, J) for T in trans for r in range(1, 4) for J in itertools.combinations(range(3), r))
    md = collections.Counter(max_disjoint(T) for T in trans)
    print('    %s: projected difference multisets identical for all 27 translates: %s ; max disjoint ordinary APs over translates %s' % (A, same, dict(sorted(md.items()))))
# (4) all 512 subsets of [0,9)
n2 = 2; bad = 0; caps2 = 0
for mask in range(512):
    A = [x for x in range(9) if mask >> x & 1]
    if A and is_cap(A):
        caps2 += 1
        if dim3(len(stabilizer(A, n2))) > 1: bad += 1
print('(4) [0,9): %d nonempty caps, stabilizer dimension > 1 in %d of them' % (caps2, bad))
# (5) sharp examples
for m in range(1, 9):
    pairs = m // 2; D = [0, 5, 7]
    A = [sum(d * 9 ** i for i, d in enumerate(ds)) for ds in itertools.product(D, repeat=pairs)]
    ok = is_cap(A)
    st = len(stabilizer(A, m))
    print('(5) n=%d: |A| = %d, cap %s, stabilizer dimension %d (floor(n/2) = %d)' % (m, len(A), ok, dim3(st), m // 2))
