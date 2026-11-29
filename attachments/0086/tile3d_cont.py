"""3D continuum tile pipeline (route B): build open rational polytope pieces with quadratic heights (common Q), compute
the exact volume of the union, and certify every continuum midpoint row with ChatGPT's verifier
(work/phase8_quadratic_transfer.py, generate + verify).  Pieces must have disjoint interiors.
usage: tile3d_cont.py NAME   (candidates defined below)"""
import sys, json, itertools, subprocess
from fractions import Fraction as F

def vertices(planes, d=3):
    """exact vertices of {x : n.x >= b for all planes} (planes include cube walls)"""
    import itertools
    V = set()
    for tri in itertools.combinations(planes, d):
        A = [list(p[:d]) for p in tri]; b = [p[d] for p in tri]
        # solve A x = b exactly (Cramer)
        def det3(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
        D = det3(A)
        if D == 0: continue
        x = []
        for c in range(d):
            M = [row[:] for row in A]
            for r in range(d): M[r][c] = b[r]
            x.append(det3(M) / D)
        if all(sum(p[i]*x[i] for i in range(d)) >= p[d] for p in planes): V.add(tuple(x))
    return list(V)

def volume(planes):
    from scipy.spatial import ConvexHull
    V = vertices(planes)
    if len(V) < 4: return F(0)
    import numpy as np
    pts = np.array([[float(v) for v in p] for p in V])
    try: h = ConvexHull(pts)
    except Exception: return F(0)
    # exact volume: fan triangulation of the hull facets from an interior point (rational vertices)
    c = tuple(sum(v[i] for v in V) / len(V) for i in range(3))
    vol = F(0)
    for simplex in h.simplices:
        a, b, e = (V[k] for k in simplex)
        m = [[a[i]-c[i] for i in range(3)], [b[i]-c[i] for i in range(3)], [e[i]-c[i] for i in range(3)]]
        det = (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
        vol += abs(det) / 6
    return vol

CUBE = [((1,0,0),0), ((-1,0,0),-1), ((0,1,0),0), ((0,-1,0),-1), ((0,0,1),0), ((0,0,-1),-1)]
def P(*cons):    # cons: (n1, n2, n3, b) meaning n.x > b
    return [tuple(F(v) for v in c) for c in cons]

def product_tile(eps=F(1, 60)):
    """published planar tile (x1, x2) x (0, 1/2) in x3; height a(x1+x2)^2 + 6 g(x1) + 2 x3^2"""
    a = 24 / eps**2
    high = [(1, 1, 0, F(7, 6) + eps), (-1, -1, 0, -F(17, 12))]
    pieces = [
        dict(planes=P((1, 0, 0, F(1, 2)), (1, 1, 0, F(2, 3)), (-1, -1, 0, -F(7, 6)), (0, 0, -1, -F(1, 2))), right=1),
        dict(planes=P((1, 0, 0, F(1, 2)), (0, -1, 0, -F(1, 2)), *high, (0, 0, -1, -F(1, 2))), right=1),
        dict(planes=P((-1, 0, 0, -F(1, 2)), (0, 1, 0, F(1, 2)), (2, 1, 0, F(3, 2) + eps), *high, (0, 0, -1, -F(1, 2))), right=0)]
    Q = [[a + 6, a, 0], [a, a, 0], [0, 0, 2]]
    out = []
    for p in pieces:
        out.append(dict(planes=[[str(v) for v in c] for c in p['planes']], linear=[str(-6 * p['right']), '0', '0'], constant=str(F(3, 2) * p['right'])))
    return dict(Q=[[str(v) for v in row] for row in Q], pieces=out)

CANDIDATES = {'product': product_tile}
def halfshift_tile(eps=F(1, 60), K=F(4), lam=F(0)):
    """T x (0,1/2)  u  (T + (1/2,0)) x (1/2,1): every x3-fibre has length 1/2; height on the shifted copy = the planar
    height of the unshifted point (g is 1/2-periodic, the s2 term becomes A s2^2 +- A s2 + A/4) plus K x3^2 + lam x3."""
    a = 24 / eps**2
    hi = [(1, 1, F(7, 6) + eps), (-1, -1, -F(17, 12))]
    R = [  # (planes in (x1, x2) as (n1, n2, b) meaning n.x > b, fold side of x1: 1 = right half)
        ([(1, 0, F(1, 2)), (1, 1, F(2, 3)), (-1, -1, -F(7, 6))], 1),
        ([(1, 0, F(1, 2)), (0, -1, -F(1, 2))] + hi, 1),
        ([(-1, 0, -F(1, 2)), (0, 1, F(1, 2)), (2, 1, F(3, 2) + eps)] + hi, 0)]
    pieces = []
    for planes, right in R:
        # lower copy: x3 in (0, 1/2); height a s2^2 + 6 g(x1) + K x3^2 + lam x3
        pl = [(n1, n2, 0, b) for n1, n2, b in planes] + [(0, 0, -1, -F(1, 2))]
        pieces.append(dict(planes=[[str(v) for v in c] for c in pl], linear=[str(-6 * right), '0', str(lam)], constant=str(F(3, 2) * right)))
        # upper copy: shift x1 by -1/2 (right half -> left half) or +1/2 (left -> right); x3 in (1/2, 1)
        sh = -F(1, 2) if right else F(1, 2)       # x1' = x1 + sh
        # original constraint n1 x1 + n2 x2 > b with x1 = x1' - sh  ->  n1 x1' + n2 x2 > b + n1 sh
        pl2 = [(n1, n2, 0, b + n1 * sh) for n1, n2, b in planes] + [(0, 0, 1, F(1, 2))]
        pl2 += [(1, 0, 0, sh), (-1, 0, 0, -(1 + sh))]      # original cube wall 0 < x1 < 1, shifted
        newright = 0 if right else 1
        # height: a (s2' - sh)^2 + 6 g(x1') + K x3^2 + lam x3 = a s2'^2 - 2 a sh s2' + a sh^2 + 6 g(x1') + ...
        lin = [-2 * a * sh - 6 * newright, -2 * a * sh, lam]
        const = a * sh * sh + F(3, 2) * newright
        pieces.append(dict(planes=[[str(v) for v in c] for c in pl2], linear=[str(v) for v in lin], constant=str(const)))
    Q = [[a + 6, a, 0], [a, a, 0], [0, 0, K]]
    return dict(Q=[[str(v) for v in row] for row in Q], pieces=pieces)

CANDIDATES['halfshift'] = halfshift_tile


if __name__ == '__main__':
    name = sys.argv[1]
    tile = CANDIDATES[name]()
    vol = F(0)
    for p in tile['pieces']:
        planes = [tuple(F(v) for v in c) for c in p['planes']] + [tuple(F(v) for v in n) + (F(b),) for n, b in CUBE]
        vol += volume(planes)
    print('%s: %d pieces, exact volume %s = %.6f  (record threshold (7/24)^(3/2) = 0.157518; product 7/48 = %.6f)'
          % (name, len(tile['pieces']), vol, float(vol), 7 / 48))
    json.dump(tile, open('tile_%s.json' % name, 'w'))
    if '--certify' in sys.argv:
        r = subprocess.run([sys.executable, '-I', 'work/phase8_quadratic_transfer.py', 'generate', 'cert_%s.json' % name, '--tile', 'tile_%s.json' % name], capture_output=True, text=True)
        print('generate:', (r.stdout + r.stderr).strip()[-600:])
        r = subprocess.run([sys.executable, '-I', 'work/phase8_quadratic_transfer.py', 'verify', 'cert_%s.json' % name, '--tile', 'tile_%s.json' % name], capture_output=True, text=True)
        print('verify:', (r.stdout + r.stderr).strip()[-600:])
