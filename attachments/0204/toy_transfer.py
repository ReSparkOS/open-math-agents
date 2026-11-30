"""End-to-end toy test of the mixed-prime transfer (0203): input cap -> covering coloring -> palette in Z/p -> full graph
-> CRT -> ordinary integers. Every claimed property is checked by brute force, independently of the construction."""
import random, itertools, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
qs = [11, 13]; p = 101                                  # pairwise coprime odd moduli; output prime p
G = list(itertools.product(*[range(q) for q in qs])); V = len(G)
add = lambda x, y: tuple((a + b) % q for a, b, q in zip(x, y, qs))
half = lambda s: tuple((a * (q + 1) // 2) % q for a, q in zip(s, qs))
def is_cap(S):
    S = set(S)
    return not any(half(add(x, z)) in S for x, z in itertools.combinations(S, 2))
best = []                                              # 1. a large cap in the input group (random greedy)
for _ in range(300):
    order = G[:]; random.shuffle(order); C = []
    for v in order:
        if all(half(add(v, z)) not in C and add(add(v, v), tuple((-c) % q for c, q in zip(z, qs))) not in C for z in C) and is_cap(C + [v]):
            C.append(v)
    if len(C) > len(best): best = C
C = best; assert is_cap(C)
color = {}; k = 0                                      # 2. cover by translates, colour by first covering translate
while len(color) < V:
    t = max(G, key=lambda t: sum(1 for c in C if add(c, t) not in color))
    for c in C:
        u = add(c, t)
        if u not in color: color[u] = k
    k += 1
for j in range(k): assert is_cap([u for u in G if color[u] == j])
pal = [n for n in range(p // 2) if '2' not in format(n, 'b') or True]
pal = [n for n in range(p // 2) if all(d in '01' for d in (lambda m: (lambda s: s)(''.join(str((m // 3**i) % 3) for i in range(6))))(n))]
assert len(pal) >= k, (len(pal), k)                    # 3. palette: a cap in Z/p (base-3 digits 0/1, inside [0, p/2))
assert not any((a + c) % p == (2 * b) % p and a != c for a in pal for b in pal for c in pal)
f = {u: pal[color[u]] for u in G}                      # 4. the full graph, checked directly in Z/11 x Z/13 x Z/101
graph = {u + (f[u],) for u in G}
mods = qs + [p]
def mid3(x, z): return tuple(((a + b) * (m + 1) // 2) % m for a, b, m in zip(x, z, mods))
bad = sum(1 for x, z in itertools.combinations(graph, 2) if mid3(x, z) in graph)
Nn = V * p                                              # 5. CRT to Z/(pV), representatives in [0, pV)
def crt(r):
    x = 0
    for a, m in zip(r, mods):
        Mi = Nn // m; x += a * Mi * pow(Mi, -1, m)
    return x % Nn
A = sorted(crt(g) for g in graph); As = set(A)
assert len(As) == V
ap = sum(1 for i, x in enumerate(A) for z in A[i + 1:] if (x + z) % 2 == 0 and (x + z) // 2 in As)
print('cap %d of %d, %d colours, palette %d of Z/%d; graph rows found %d; integers %d in [0,%d), 3-APs found %d' % (len(C), V, k, len(pal), p, bad, len(A), Nn, ap))
