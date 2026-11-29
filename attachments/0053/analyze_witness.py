"""Where does a band/window exchange put its points?  For a witness saved by band_job.py (--witness), list the points
added to / removed from the sampled published set, with the torus distance (in grid steps 1/q) from each changed point
to the boundary of the published polygons, and recheck admissibility of the whole witness from its saved ranks.
A pure perimeter effect shows every changed point within about one grid step of a polygon edge.
usage: analyze_witness.py witness.json
"""
import sys, json, math, itertools
from fractions import Fraction as Q

def hull(points):
    points = sorted(set(points))
    def cross(a, b, c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def chain(order):
        side = []
        for p in order:
            while len(side) >= 2 and cross(side[-2], side[-1], p) <= 0: side.pop()
            side.append(p)
        return side
    if len(points) < 3: return []
    poly = chain(points)[:-1] + chain(list(reversed(points)))[:-1]
    return poly if len(poly) >= 3 else []
def restrict(poly, f):
    out = []
    for a, b in zip(poly, poly[1:] + poly[:1]):
        fa, fb = f(a), f(b)
        if fa >= 0: out.append(a)
        if fa * fb < 0:
            t = fa / (fa - fb); out.append(tuple(u + t * (v - u) for u, v in zip(a, b)))
    return hull(out)
def rect(x0, x1, y0, y1): return [(Q(x0), Q(y0)), (Q(x1), Q(y0)), (Q(x1), Q(y1)), (Q(x0), Q(y1))]
def cut(poly, cons):
    for a, b, c in cons: poly = restrict(poly, lambda p, a=a, b=b, c=c: a * p[0] + b * p[1] - c)
    return poly
def source_regions(t=Q(2, 3), eps=Q(1, 10000)):
    half = Q(1, 2); u = t + half; v = t + Q(3, 4)
    return [cut(rect(half, 1, 0, 1), [(1, 1, t), (-1, -1, -u)]),
            cut(rect(half, 1, 0, half), [(1, 1, u + eps), (-1, -1, -v)]),
            cut(rect(0, half, half, 1), [(1, 1, u + eps), (-1, -1, -v), (2, 1, 3 * half + eps)])]
def inside(poly, p):
    n = len(poly)
    for k in range(n):
        a, b = poly[k], poly[(k + 1) % n]
        if (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0]) <= 0: return False
    return True
def seg_dist(p, a, b):
    ax, ay, bx, by, px, py = map(float, (a[0], a[1], b[0], b[1], p[0], p[1]))
    dx, dy = bx - ax, by - ay; L = dx * dx + dy * dy
    t = 0 if L == 0 else max(0, min(1, ((px - ax) * dx + (py - ay) * dy) / L))
    return math.hypot(px - ax - t * dx, py - ay - t * dy)

W = json.load(open(sys.argv[1])); n = W['n']; q = W['q']; ph = (Q(W['phase'][0]), Q(W['phase'][1]))
REG = source_regions()
pt = lambda i, j: ((i + ph[0]) / q, (j + ph[1]) / q)
S0 = set((i, j) for i in range(q) for j in range(q) if any(inside(R, pt(i, j)) for R in REG))
S = set(tuple(p) for p in W['points'])
def bdist(i, j):
    x, y = pt(i, j); best = 9
    for R in REG:
        for k in range(len(R)):
            for sx, sy in itertools.product((-1, 0, 1), repeat=2):
                best = min(best, seg_dist((x + sx, y + sy), R[k], R[(k + 1) % len(R)]))
    return best * q
added = sorted(S - S0); removed = sorted(S0 - S)
print('q=%d  |S0|=%d  |S|=%d  added %d  removed %d  net %+d' % (q, len(S0), len(S), len(added), len(removed), len(S) - len(S0)))
for name, L in (('added', added), ('removed', removed)):
    ds = sorted(round(bdist(i, j), 3) for i, j in L)
    print('  %s: distance to polygon boundary in grid steps: %s' % (name, ds))
    hist = {}
    for d in ds: hist[math.ceil(d)] = hist.get(math.ceil(d), 0) + 1
    print('     histogram (ceil steps):', dict(sorted(hist.items())))
# admissibility recheck from the saved ranks (cap-free rank model)
rank = {tuple(json.loads(k)): v for k, v in W['ranks'].items()}
base = lambda p: (p[0] % n, p[1] % n)
bad = 0; Ls = sorted(S)
for ia, x in enumerate(Ls):
    for z in Ls[ia + 1:]:
        if (x[0] + z[0]) % 2 or (x[1] + z[1]) % 2: continue
        b0 = ((x[0] + z[0]) // 2, (x[1] + z[1]) // 2)
        for di in (0, n):
            for dj in (0, n):
                y = ((b0[0] + di) % q, (b0[1] + dj) % q)
                if y in S and y != x and y != z and min(rank[base(x)], rank[base(z)]) >= rank[base(y)]: bad += 1
print('  rank recheck: %d violated midpoint triples' % bad)
