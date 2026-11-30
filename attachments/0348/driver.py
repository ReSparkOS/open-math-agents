"""Usage: driver.py MODS BLOCKS TARGET K [layerhi]
MODS like 7,7,3 ; BLOCKS like '0.1:7/2:3' (coordinate groups and prime for AGL).
Decides whether a peelable set of size >= TARGET exists, by splitting on orbit
representatives of the first K deleted points."""
import sys, time, json
from group import Group, mask
from symm import agl_perms, prefix_reps
from prefix_sat import solve_case

def parse_blocks(s):
    out = []
    for b in s.split('/'):
        c, p = b.split(':'); out.append((tuple(int(v) for v in c.split('.')), int(p)))
    return out

def decide(mods, blocks, target, k, layerhi=None, verbose=True, stop_on_sat=True, log=None):
    G = Group(mods)
    perms = agl_perms(G, blocks)
    lb = None
    if layerhi:
        L = mods[-1]
        lb = [([i for i, e in enumerate(G.elems) if e[-1] == v], None, layerhi) for v in range(L)]
    cases = list(prefix_reps(perms, G.n, k))
    import os
    sh = os.environ.get('SHARD')
    if sh:
        i, m = map(int, sh.split('/')); cases = cases[i::m]
    if verbose: print(f'G={mods} |Gamma|={len(perms)} target={target} k={k} cases={len(cases)}', flush=True)
    found = None; tot = 0; t0 = time.time()
    for pre, st in cases:
        res, F, dt = solve_case(G, target, list(pre), layer_bounds=lb)
        tot += dt
        rec = dict(prefix=[G.elems[p] for p in pre], result=res, secs=round(dt, 2))
        if F:
            assert G.peelable(mask(F)) and len(F) >= target
            rec['F'] = [G.elems[p] for p in F]
        if log: log.write(json.dumps(rec) + '\n'); log.flush()
        if verbose: print(pre, res, f'{dt:.1f}s', flush=True)
        if res == 'SAT':
            found = F
            if stop_on_sat: break
    if verbose: print('RESULT', 'SAT' if found else 'UNSAT', f'solver {tot:.1f}s wall {time.time()-t0:.1f}s', flush=True)
    return found

if __name__ == '__main__':
    mods = [int(v) for v in sys.argv[1].split(',')]
    blocks = parse_blocks(sys.argv[2])
    target = int(sys.argv[3]); k = int(sys.argv[4])
    layerhi = int(sys.argv[5]) if len(sys.argv) > 5 else None
    logp = sys.argv[6] if len(sys.argv) > 6 else None
    log = open(logp, 'w') if logp else None
    decide(mods, blocks, target, k, layerhi, log=log)
