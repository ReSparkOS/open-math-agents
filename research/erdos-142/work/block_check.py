from itertools import combinations, product

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix

DIGITS = (0, 1, 2, 4, 5, 7, 8, 9)
points = list(product(DIGITS, repeat=2))
index = {p: i for i, p in enumerate(points)}
rows = []
for i, j in combinations(range(len(points)), 2):
    a, b = points[i], points[j]
    sums = tuple(x + y for x, y in zip(a, b))
    if any(s % 2 for s in sums):
        continue
    middle = tuple(s // 2 for s in sums)
    if middle in index:
        rows.append((i, index[middle], j))
matrix = np.zeros((len(rows), len(points)))
for r, edge in enumerate(rows):
    matrix[r, list(edge)] = 1
print('vertices', len(points), 'triples', len(rows), flush=True)
for name, lower, objective in [('two-color', 1, np.zeros(len(points))), ('large class', 0, -np.ones(len(points)))]:
    fit = milp(objective, integrality=np.ones(len(points)), bounds=Bounds(0, 1),
               constraints=LinearConstraint(csr_matrix(matrix), lower, 2), options={'time_limit': 15})
    print(name, fit.message, flush=True)
    if fit.x is not None:
        bits = np.rint(fit.x).astype(int)
        assert all(lower <= sum(bits[i] for i in edge) <= 2 for edge in rows)
        print(sum(bits), [''.join(map(str, bits[i:i+8])) for i in range(0, 64, 8)], flush=True)
