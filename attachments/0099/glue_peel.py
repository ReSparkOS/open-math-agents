"""Independent checks of ChatGPT's 0094 narrow-layer gluing at trim 1/60 (P = EHPS tile, V = its sumset hole).
1. Hole check by a different method: for sampled v in V, v - P (all four lifts) meets P in a set of zero area
   (exact convex clipping), so v is not in P + P.
2. Height-free peeling of a grid sample of  P x (0,1/2)  u  {p : {2p} in V} x (2/3, 5/6)."""
import sys, json, itertools, random
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, sys.argv[1])                     # ChatGPT's work dir (torus_polygons)
from torus_polygons import source_regions, add, scale, rect, subtract, area
exec(open('peel3d.py').read().split("if __name__ == '__main__':")[0])
eps = F(1, 60); q = int(sys.argv[2])
P = source_regions(eps=eps)                          # three convex polygons (vertex lists)
def holes_of(pieces):
    hs = [rect()]
    for a, b in itertools.combinations_with_replacement(pieces, 2):
        s = add(a, b)
        for i, j in itertools.product(range(2), repeat=2):
            hs = [h for r in hs for h in subtract(r, scale(s, 1, (-i, -j)))]
    return hs
V = holes_of(P); print('hole pieces', [str(area(h)) for h in V])
def clip(poly, a, b, c):                             # keep a x + b y >= c
    out = []
    for p, r in zip(poly, poly[1:] + poly[:1]):
        s = a * p[0] + b * p[1] - c; t = a * r[0] + b * r[1] - c
        if s >= 0: out.append(p)
        if s * t < 0: out.append(tuple((s * y - t * x) / (s - t) for x, y in zip(p, r)))
    return out
def edges(poly):                                     # half-planes of a convex CCW polygon
    A = sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(poly, poly[1:] + poly[:1]))
    sg = 1 if A > 0 else -1
    for p, r in zip(poly, poly[1:] + poly[:1]):
        a, b = -(r[1] - p[1]) * sg, (r[0] - p[0]) * sg
        yield a, b, a * p[0] + b * p[1]
def parea(poly):
    return abs(sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(poly, poly[1:] + poly[:1]))) / 2 if len(poly) >= 3 else F(0)
def inside_open(poly, pt):
    return all(a * pt[0] + b * pt[1] > c for a, b, c in edges(poly))
def in_hole(v):
    for i, j in itertools.product(range(-1, 2), repeat=2):        # v - P + (i, j) against P
        for A_ in P:
            R = [(v[0] - x + i, v[1] - y + j) for (x, y) in A_][::-1]
            for B_ in P:
                poly = B_
                for a, b, c in edges(R): poly = clip(poly, a, b, c)
                if parea(poly) > 0: return False
    return True
rng = random.Random(5); ok = 0; tried = 0
for h in V:
    xs = [p[0] for p in h]; ys = [p[1] for p in h]
    while tried < 40 * (V.index(h) + 1):
        v = (F(rng.randint(0, 10 ** 6), 10 ** 6) * (max(xs) - min(xs)) + min(xs), F(rng.randint(0, 10 ** 6), 10 ** 6) * (max(ys) - min(ys)) + min(ys))
        if not inside_open(h, v): continue
        tried += 1; ok += in_hole(v)
print('hole check: %d of %d sampled interior points of V are outside P + P (exact clipping)' % (ok, tried))
# grid sample of the glued set
tile = json.load(open('tile_product.json'))                  # EHPS pieces x (0, 1/2) at eps = 1/60
phase = [F(1, 7), F(2, 11), F(3, 13)]
Sg, ties = grid_membership(tile, q, phase)
n_low = int(Sg.sum()); add_pts = 0
for i, j, k in itertools.product(range(q), repeat=3):
    z = (k + phase[2]) / q
    if not (F(2, 3) < z < F(5, 6)): continue
    x = (i + phase[0]) / q; y = (j + phase[1]) / q
    v = ((2 * x) % 1, (2 * y) % 1)
    if v[0] < F(5, 6) or v[1] < F(5, 6): continue
    if any(inside_open(h, v) for h in V): Sg[i, j, k] = True; add_pts += 1
print('q=%d: lower block %d points, narrow layer %d points (expected about %.0f), boundary ties %d'
      % (q, n_low, add_pts, float(sum(area(h) for h in V)) * q ** 3 / 6, ties))
K, rounds, rpr = peel(Sg, q, verbose=False)
print('peeling: %d rounds, core %d  %s' % (rounds, int(K.sum()), 'PEELS COMPLETELY' if not K.any() else 'OBSTRUCTION'))
