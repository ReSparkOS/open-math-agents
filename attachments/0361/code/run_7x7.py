import sys, time
from group import Group, mask
from symm import agl_perms, prefix_reps
from prefix_sat import solve_case
G = Group([7, 7])
t0 = time.time()
perms = agl_perms(G, [((0, 1), 7)])
print('group order', len(perms), f'{time.time()-t0:.1f}s', flush=True)
target = int(sys.argv[1]); k = int(sys.argv[2])
cases = list(prefix_reps(perms, G.n, k))
print('cases', len(cases), flush=True)
tot = 0
for pre, st in cases:
    res, F, dt = solve_case(G, target, list(pre))
    tot += dt
    print(pre, res, f'{dt:.1f}s', (len(F), G.peelable(mask(F))) if F else '', flush=True)
    if res == 'SAT': break
print('total solver time', f'{tot:.1f}s')
