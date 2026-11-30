"""Exact first-jet and chart-offset test for rational planar quadratic charts.

With no arguments run the five self-checks. Otherwise supply a JSON list of
objects with keys center=[x,y], Q=[q11,q12,q22], c, and polygon (counterclockwise
convex physical vertices). Input rationals may be integers or fraction strings.
The input must give disjoint chart interiors in the fundamental square.
The program tests degeneracies. It does not test weak Jensen on the input.
"""
import itertools
import json
import sys
from fractions import Fraction as F


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def planes(vertices):
    sides = []
    for p, q in zip(vertices, vertices[1:] + vertices[:1]):
        dx, dy = sub(q, p)
        sides.append((-dy, dx, dx*p[1] - dy*p[0]))
    return sides


def intersection_area(polylist):
    constraints = [line for poly in polylist for line in planes(poly)]
    points = set()
    for (a,b,c), (u,v,w) in itertools.combinations(constraints, 2):
        det = a*v-b*u
        if det:
            x, y = (c*v-b*w)/det, (a*w-c*u)/det
            if all(e*x+f*y >= g for e,f,g in constraints):
                points.add((x,y))
    pts = sorted(points)
    if len(pts) < 3:
        return F(0)

    def hull(chain):
        h = []
        for x in chain:
            while len(h) > 1 and cross(sub(h[-1], h[-2]), sub(x, h[-1])) <= 0:
                h.pop()
            h.append(x)
        return h

    border = hull(pts)[:-1] + hull(pts[::-1])[:-1]
    return sum(cross(p,q) for p,q in zip(border, border[1:]+border[:1])) / 2


def read_chart(record):
    cen = tuple(map(F, record['center']))
    coeff = tuple(map(F, record['Q']))
    assert coeff[0] > 0 and coeff[0]*coeff[2] > coeff[1]**2
    polygon = [sub(tuple(map(F, v)),cen) for v in record['polygon']]
    assert len(polygon) >= 3
    for a,b,c in planes(polygon):
        assert any(a*x+b*y > c for x,y in polygon)
        assert all(a*x+b*y >= c for x,y in polygon)
    return cen, (coeff, F(record['c'])), polygon


def offset_certificate(charts):
    n = len(charts)
    parent = list(range(n))

    def root(j):
        while parent[j] != j:
            j = parent[j]
        return j

    ties, rows = [], []
    for j,(b,form,polygon) in enumerate(charts):
        for i,k in itertools.combinations_with_replacement(range(n), 2):
            a,ifa,poly_a = charts[i]
            c,ifc,poly_c = charts[k]
            if ifa != form or ifc != form:
                continue
            if any((a[d]+c[d]-2*b[d]).denominator != 1 for d in (0,1)):
                continue
            if i == j == k or not intersection_area([poly_a,polygon,poly_c]):
                continue
            if all((a[d]-c[d]).denominator == 1 for d in (0,1)):
                parent[root(i)] = root(j)
                parent[root(k)] = root(j)
                ties.append((i,j,k))
            else:
                rows.append((i,j,k))

    active = {root(i) for i in range(n)}
    collapsed = {(root(i),root(j),root(k)) for i,j,k in rows}
    scores = {}
    while active:
        middle = {j for i,j,k in collapsed if {i,j,k} <= active}
        exposed = active - middle
        if not exposed:
            break
        scores.update({i: 3**len(active) for i in exposed})
        active = middle
    result = {'ties': ties, 'proper_rows': rows}
    if active:
        result['closed_classes'] = sorted(active)
    else:
        d = [scores[root(i)] for i in range(n)]
        assert all(d[i]+d[k]-2*d[j] >= 1 for i,j,k in rows)
        assert all(d[i] == d[j] == d[k] for i,j,k in ties)
        result['offsets'] = d
    return result


def cover(q, sites):
    out = []
    for i in sites:
        lo, hi = F(i,q), F(2*i+1,2*q)
        out.append(read_chart(dict(center=[lo,0], Q=[q*q,0,1], c=0,
                              polygon=[(lo,0),(hi,0),(hi,F(1,2)),(lo,F(1,2))])))
    return out


def main():
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding='utf8') as file:
            charts = list(map(read_chart, json.load(file)))
        print(json.dumps(offset_certificate(charts), indent=2))
        return
    for q, sites, feasible, expected in [
        (2, [0,1], True, 0), (3, [0,1,2], False, 3),
        (6, [0,1,2], True, 1), (5, [0,1,2,3], False, 4),
        (7, [0,1,3], True, 0)
    ]:
        charts = cover(q, sites)
        assert intersection_area([charts[0][2]]) == F(1,4*q)
        cert = offset_certificate(charts)
        assert (len(cert['proper_rows']), 'offsets' in cert) == (expected, feasible)
        phrase = ('offsets '+str(cert['offsets']) if feasible
                  else 'closed classes '+str(cert['closed_classes']))
        print(f'q={q}; sites={sites}; chart area={F(1,4*q)}; '
              f'{expected} proper row(s); {phrase}')


if __name__ == '__main__':
    main()
