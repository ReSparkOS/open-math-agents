"""Independent re-implementation of the exact least height cap of a subset S of the cyclic group Z_M (M odd).
Reversed height g >= 0 with 2 g(y) >= g(x) + g(z) + 1 whenever x != z, y in S and 2y = x + z (mod M). The least such g
is the least fixed point of g(y) <- max(g(y), ceil((g(x) + g(z) + 1) / 2)); its maximum is the least cap.
Here it is computed by a worklist over the midpoint relation (not by sweeps), and the result is verified directly."""
import sys, json, time
def least_cap(M, S, limit=10**7):
    S = sorted(set(S)); inS = set(S); inv2 = pow(2, -1, M)
    g = {x: 0 for x in S}
    # pairs through which y is constrained: all x in S, z = 2y - x in S, x != z
    partners = {y: [(x, (2 * y - x) % M) for x in S if x < (2 * y - x) % M and (2 * y - x) % M in inS] for y in S}
    # mids[x] = list of y for which x is an endpoint
    mids = {x: [] for x in S}
    for y, ps in partners.items():
        for x, z in ps: mids[x].append(y); mids[z].append(y)
    work = list(S); queued = set(S)
    while work:
        y = work.pop(); queued.discard(y)
        need = 0
        for x, z in partners[y]:
            v = (g[x] + g[z] + 2) // 2
            if v > need: need = v
        if need > g[y]:
            g[y] = need
            if need > limit: return None, None
            for y2 in mids[y]:
                if y2 not in queued: queued.add(y2); work.append(y2)
    cap = max(g.values()) if g else 0
    bad = sum(1 for y in S for x, z in partners[y] if 2 * g[y] < g[x] + g[z] + 1)
    return cap, bad
if __name__ == '__main__':
    base = sys.argv[1]
    for M in [int(x) for x in sys.argv[2].split(",")]:
        try: d = json.load(open('%s/cyclic-minimum-%d.json' % (base, M)))
        except Exception as e: print(M, 'no file', e); continue
        S = d.get('residues') or d.get('set'); t0 = time.time()
        cap, bad = least_cap(M, S)
        print('M=%d |S|=%d my least cap=%s violations=%s | their file: %s | %.1fs' % (M, len(S), cap, bad, {k: v for k, v in d.items() if k not in ('residues', 'heights', 'set')}, time.time() - t0), flush=True)
