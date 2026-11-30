import json, glob, sys
from group import Group
from symm import agl_perms, orbit_reps
G = Group([7,7,3]); perms = agl_perms(G, [((0,1),7), ((2,),3)])
cache = {}
def nkids(pre):
    key = tuple(pre)
    if key not in cache:
        st = perms
        for q in pre: st = st[st[:, q] == q]
        cache[key] = len(orbit_reps(st, [q for q in range(G.n) if q not in pre]))
    return cache[key]
pat = sys.argv[1]; k0 = int(sys.argv[2])
for f in sorted(glob.glob(pat)):
    recs = [json.loads(l) for l in open(f)]
    shard = int(f.split('_s')[-1].split('.')[0])
    ntop = len(list(range(40))[shard::8])
    done = 0.0
    for r in recs:
        pre = [G.idx[tuple(e)] for e in r['prefix']]
        if r['result'] == 'TIMEOUT': continue
        w = 1.0 / ntop
        for d in range(k0, len(pre)):
            w /= nkids(pre[:d])
        done += w
    print(f, f'{100*done:.1f}% done', len(recs), 'records')
