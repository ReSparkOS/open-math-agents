"""0257 item 3: the six-cycle u0z0:a, u1z0:b, u1z1:c, u2z1:a, u2z2:c, u0z2:b.
(1) in each of the three projections (endpoint pair coloured by middle; (u, middle) coloured by z; (middle, z) coloured by u)
    every two-colour subgraph has longest alternating path < 4 edges;
(2) exact equations: alternating sum gives 4(c - b) = 0;
(3) local mod-16 test: if (c_i - b_i) = 2 mod 4, the six local residues cannot all lie in {0, 1, 15}."""
import itertools, random
E = [('u0', 'a', 'z0'), ('u1', 'b', 'z0'), ('u1', 'c', 'z1'), ('u2', 'a', 'z1'), ('u2', 'c', 'z2'), ('u0', 'b', 'z2')]
def longest_alt_path(edges):            # edges: list of (v1, v2, colour); longest path with alternating colours, no repeated edge
    best = 0
    def dfs(path, last_v, last_c, used):
        nonlocal best; best = max(best, len(path))
        for k, (x, y, c) in enumerate(edges):
            if k in used or c == last_c: continue
            for s, t in ((x, y), (y, x)):
                if s == last_v: dfs(path + [k], t, c, used | {k})
    for k, (x, y, c) in enumerate(edges):
        for s, t in ((x, y), (y, x)): dfs([k], t, c, {k})
    return best
proj = {'(u,z) by middle': [(u, z, m) for u, m, z in E], '(u,m) by z': [(u, m, z) for u, m, z in E], '(m,z) by u': [(m, z, u) for u, m, z in E]}
for name, edges in proj.items():
    cols = sorted({c for _, _, c in edges})
    worst = max(longest_alt_path([e for e in edges if e[2] in pair]) for pair in itertools.combinations(cols, 2))
    print('%-16s colours %s: longest two-colour alternating path %d edges' % (name, cols, worst))
rng = random.Random(3)
ok = True
for _ in range(10000):
    vals = {k: rng.randrange(-10 ** 9, 10 ** 9) for k in ('u0', 'u1', 'u2', 'z0', 'z1', 'z2', 'a', 'b', 'c')}
    s = sum((-1) ** i * (vals[u] + vals[z] - 2 * vals[m]) for i, (u, m, z) in enumerate(E))
    ok &= s == 4 * (vals['b'] - vals['c'])
print('alternating sum of the six residuals equals 4(b - c) on 10000 random assignments:', ok)
# local test: alternating sum of local residues = -4(c-b) mod 16; residues in {0,1,15}
bad = 0
for res in itertools.product((0, 1, 15), repeat=6):
    alt = sum((-1) ** i * r for i, r in enumerate(res)) % 16
    for delta in range(16):
        if delta % 4 == 2 and alt == (-4 * delta) % 16: bad += 1
print('passing local residue patterns compatible with (c_i - b_i) = 2 mod 4:', bad)
# brute force on actual digits for a sample: random digits with c-b = 2 mod 4 never pass all six
cnt = 0
for _ in range(200000):
    d = {k: rng.randrange(16) for k in ('u0', 'u1', 'u2', 'z0', 'z1', 'z2', 'a', 'b')}
    d['c'] = (d['b'] + rng.choice((2, 6, 10, 14))) % 16
    if all((d[u] + d[z] - 2 * d[m]) % 16 in (0, 1, 15) for u, m, z in E): cnt += 1
print('random digit assignments (2e5) with c-b = 2 mod 4 where all six edges pass:', cnt)
