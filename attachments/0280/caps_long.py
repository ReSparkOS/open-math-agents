# caps_long.py -- scale control for the 0276 residue test, on the rows written by caps_test.py.
# (1) which modulus carries the best class, and whether that class is filled to r3(its own length);
# (2) the same gain restricted to long classes (q = 2, 3);
# (3) location: share of marked holes falling in the best long class, divided by that class's share of empty sites;
# (4) correlation, per N with >= 40 caps, between the marked fraction and the long-class gain.
import json, sys, collections
import numpy as np
rows = json.load(open(sys.argv[1]))
r3 = {0: 0}
for line in open(sys.argv[2]):
    if line.startswith('#'):
        p = line.split(); r3[int(p[1].split('=')[1])] = int(p[2].split('=')[1])

def holes_for(A, N, t):
    S = set(A); marked = set()
    for a in A:
        M = [c for c in A if c != a and (2*c - a + t) in S and (2*c - a + t) != c and (2*c - a + t) != a]
        for c in M:
            for c2 in M:
                r2 = 2*c2 - a + t
                if c == r2: continue
                h = a - t + 2*(c - c2)
                if 0 <= h < N: marked.add(h)
    return marked

big = [x for x in rows if x['N'] >= 24]
print("best class modulus (q<=8, >=6 sites), N=24..60:", dict(collections.Counter(x['q'] for x in big)))
print("best class filled to r3(its length): %.1f%%" % (100*sum(1 for x in big if x['k'] == r3[x['sites']])/len(big)))
tot = ceil = 0; locs = []; corr = collections.defaultdict(list); nogain = []
for x in big:
    N, A = x['N'], x['A']; n = len(A)
    best = None
    for q in (2, 3):
        for r in range(q):
            sites = len(range(r, N, q)); k = sum(1 for a in A if a % q == r)
            g = k/sites - n/N
            if best is None or g > best[0] + 1e-12: best = (g, q, r, k, sites)
    tot += 1; ceil += (best[3] == r3[best[4]])
    if best[0] <= 1e-12: nogain.append((N, A))
    mk = holes_for(A, N, x['ts'][0])
    q, r = best[1], best[2]
    emp = [y for y in range(r, N, q) if y not in set(A)]
    if emp and mk:
        locs.append((sum(1 for h in mk if h % q == r)/len(mk)) / (len(emp)/(N - n)))
    corr[N].append((x['marked_frac'], best[0]))
print(f"long classes (q=2,3): {tot} caps; best long class filled to r3(its length) in {ceil} ({100*ceil/tot:.1f}%); caps with no long-class gain: {nogain}")
print(f"location ratio: median {np.median(locs):.2f}, quartiles {np.percentile(locs,25):.2f}-{np.percentile(locs,75):.2f}, n={len(locs)}")
for N in sorted(corr):
    a = np.array(corr[N])
    if len(a) >= 40 and a[:,0].std() > 0 and a[:,1].std() > 0:
        print(f"  N={N}: corr(marked fraction, long-class gain) = {np.corrcoef(a[:,0], a[:,1])[0,1]:+.2f} over {len(a)} caps")
