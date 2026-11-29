from itertools import combinations, product
import json
from pathlib import Path
import random
import numpy as np
from scipy.optimize import linprog

digits = (0, 1, 2, 4, 5, 7, 8, 9)
points = list(product(digits, repeat=2))
size = len(points)
lookup = {point: i for i, point in enumerate(points)}
partners = [[] for _ in points]
for a, c in combinations(range(size), 2):
    total = tuple(x+y for x, y in zip(points[a], points[c]))
    if any(v % 2 for v in total):
        continue
    b = lookup.get(tuple(v//2 for v in total))
    if b is not None:
        for i,j,k in [(a,b,c),(b,a,c),(c,a,b)]:
            partners[i].append((1 << j) | (1 << k))

rng = random.Random(142)
sets = set()
prices = np.ones(size)
for iteration in range(35):
    for trial in range(1600):
        order = sorted(range(size), key=lambda i: (0.01+prices[i])**0.65 * rng.random(), reverse=True)
        bits = 0
        for i in order:
            if not any((p & bits) == p for p in partners[i]):
                bits |= 1 << i
        if bits.bit_count() >= 22:
            sets.add(bits)
    masks = list(sets)
    incidence = np.array([[(bits >> i) & 1 for bits in masks] for i in range(size)])
    res = linprog(np.ones(len(masks)), A_ub=-incidence, b_ub=-np.ones(size))
    print(iteration, len(sets), round(1/res.fun,6), flush=True)
    if res.fun <= 19/8:
        cover = [(f'{bits:016x}', int(np.ceil(100000*w))) for bits,w in zip(masks,res.x) if w > 1e-9]
        total = sum(w for _,w in cover)
        counts = [sum(w for mask,w in cover if int(mask,16) >> i & 1) for i in range(size)]
        assert min(counts)*19 >= 8*total
        print(len(cover), total, min(counts))
        Path(__file__).with_name('cover_certificate.json').write_text(json.dumps(cover))
        break
    prices = -res.ineqlin.marginals * size
    sets = {bits for i,bits in enumerate(masks) if res.x[i] > 1e-9}
