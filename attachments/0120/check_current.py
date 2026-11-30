# sanity check of the MILP formulation: the published construction (patches of 0098 + 0101) must be feasible on the grid
import sys, runpy
sys.argv = ['family_milp.py', sys.argv[1], sys.argv[2], '60']
src = open('family_milp.py').read().split('t0 = time.time()\nres = milp')[0]
exec(src)
curz = np.array([1.0 if cur(a, b) else 0.0 for _, _, a, b in pts])
bounds2 = Bounds(np.r_[np.ones(n), curz], np.r_[np.full(n, Jmax), curz])
res2 = milp(np.zeros(2 * n), constraints=cons, integrality=integrality, bounds=bounds2, options={'time_limit': 120})
print('   current construction feasible in the grid model:', res2.status == 0, '(', res2.message[:50], ')')
