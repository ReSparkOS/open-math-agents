"""Exact integer replay of the 24-to-48 fixed-height refinement in messages 0076/0078.

Pass the supplied mask JSON as a filename, or use - for standard input. The
default replay checks a 114-site deletion set and a matching rational packing
of violating rows. Each packed row is checked throughout the entire open phase
square by the four corners of its affine residual. Hence every measurable
subset of the coarse-cell footprint with this fixed height has area at most
598/2304 by translated-section averaging. Use --generate with SciPy to
reconstruct the single-phase LP certificate and check its uniformity.
"""
import argparse
import json
import sys
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path


CERTIFICATE = Path(__file__).with_name('phase8_refinement_optimum.json')


def violating_edges(pts, q, phase):
    # Integer numerators in the common coordinate denominator q*scale.
    scale = lcm(*(r.denominator for r in phase))
    offset = [int(scale * r) for r in phase]
    den = q * scale
    coord = [(i * scale + offset[0], j * scale + offset[1]) for i, j in pts]
    height = [3456 * (x + y)**2 + 6 * (x % (den // 2))**2 for x, y in coord]
    lookup = {p: i for i, p in enumerate(pts)}
    edges = []
    for j, (u, v) in enumerate(pts):
        for i, (x, y) in enumerate(pts):
            k = lookup.get(((2 * u - x) % q, (2 * v - y) % q))
            if k is None or i > k:
                continue
            cost = (coord[i][0] - coord[k][0])**2 + (coord[i][1] - coord[k][1])**2
            if height[i] + height[k] - 2 * height[j] < cost:
                edges.append(tuple(sorted({i, j, k})))
    return edges


def uniform_margin(edge, pts):
    # Choose an orientation that is a modular row for all common offsets.
    # For repeated endpoints there are two orientations of a two-site support.
    orientations = (permutations(edge) if len(edge) == 3 else
                    ((edge[0], edge[1], edge[0]), (edge[1], edge[0], edge[1])))
    for i, j, k in orientations:
        x, y, z = pts[i], pts[j], pts[k]
        if any((a + c - 2 * b) % 48 for a, b, c in zip(x, y, z)):
            continue
        cost = sum((a - c)**2 for a, c in zip(x, z))
        residuals = []
        for u, v in product((0, 1), repeat=2):
            # Heights times 48², extended from inside the indexed subcell.
            # The terms in (u+v)² and u² cancel between the three heights.
            def h(p):
                a, b = p
                return 3456 * (a + b + u + v)**2 + 6 * (a % 24 + u)**2
            residuals.append(h(x) + h(z) - 2 * h(y) - cost)
        if max(residuals) < 0:
            return -max(residuals)
    raise AssertionError(f'No uniformly violating orientation for {edge}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mask')
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    assert __debug__, 'Run with assertions enabled.'
    mask = json.loads(sys.stdin.read() if args.mask == '-' else Path(args.mask).read_text())
    assert (mask['d'], mask['q'], F(mask['eps'])) == (2, 24, F(1, 12))
    coarse = sorted(map(tuple, mask['points']))
    assert len(set(coarse)) == len(coarse) == 178
    assert all(0 <= n < 24 for p in coarse for n in p)
    assert not violating_edges(coarse, 24, tuple(map(F, mask['phase'])))
    pts = sorted((2 * i + a, 2 * j + b) for i, j in coarse for a, b in product((0, 1), repeat=2))
    rows = violating_edges(pts, 48, (F(3, 17), F(5, 19)))
    assert len(pts) == 712 and len(rows) == 5013
    edges = sorted(set(rows))
    print('coarse violations: 0; refined points:', len(pts), 'violating rows:', len(rows),
          'distinct forbidden supports:', len(edges), flush=True)
    if args.generate:
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, linprog, milp
        from scipy.sparse import coo_matrix
        indices = [(i, j) for i, e in enumerate(edges) for j in e]
        a, b = zip(*indices)
        mat = coo_matrix((np.ones(len(a)), (a, b)), shape=(len(edges), len(pts))).tocsr()
        lp = linprog(np.ones(len(pts)), A_ub=-mat, b_ub=-np.ones(len(edges)), bounds=(0, None))
        assert lp.success
        res = milp(np.ones(len(pts)), integrality=np.ones(len(pts)), bounds=Bounds(0, 1),
                   constraints=LinearConstraint(mat, 1, np.inf), options={'mip_rel_gap': 0.0})
        assert res.success
        cover = [j for j, v in enumerate(res.x) if v > .5]
        weights = [(e, F(float(-v)).limit_denominator(10000))
                   for e, v in zip(edges, lp.ineqlin.marginals) if v < -1e-8]
        d = lcm(*(w.denominator for _, w in weights))
        cert = {'removed': cover, 'denominator': d,
                'packing': [[int(d*w), *e] for e, w in weights]}
    else:
        cert = json.loads(CERTIFICATE.read_text(encoding='utf-8'))

    cover = set(cert['removed'])
    assert len(cover) == len(cert['removed']) == 114
    assert cover <= set(range(len(pts))) and all(cover.intersection(e) for e in edges)
    d = cert['denominator']
    assert type(d) is int and d > 0
    supports = set(edges)
    loads = [0] * len(pts)
    total = 0
    margins = []
    for weight, *e in cert['packing']:
        assert type(weight) is int and weight > 0 and tuple(e) in supports
        margins.append(uniform_margin(e, pts))
        total += weight
        for j in e:
            loads[j] += weight
    assert max(loads) <= d and total == 114 * d
    if args.generate:
        CERTIFICATE.write_text(json.dumps(cert, separators=(',', ':')) + '\n', encoding='utf-8')
    print('minimum deletions: 114; maximum retained: 598; weighted certificate rows:',
          len(cert['packing']), 'common denominator:', d)
    print('continuum footprint upper bound at fixed height:', F(598, 48**2),
          'minimum certified corner margin:', F(min(margins), 48**2))


if __name__ == '__main__':
    main()
