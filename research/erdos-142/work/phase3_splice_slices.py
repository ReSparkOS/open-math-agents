"""Exact directional area bounds for all measurable subsets of a planar splice.

A splice replaces both coordinates' half-period lifts of the selected windows
by the same grid translate of the EHPS polygons. The circle theorem bounds
section mass by one half for every primitive integer normal.
"""
from fractions import Fraction as Q
import argparse
from collections import Counter
from itertools import product
from math import ceil, floor, gcd
import json
from pathlib import Path

from torus_polygons import area, cut, source_regions


def splice(eps, shift=(5, 6), windows=(23, 28)):
    steps = 12
    regions = source_regions(eps=eps)
    result = []
    shifts = [shift] * len(windows) if isinstance(shift[0], int) else shift
    replacements = dict(zip(windows, shifts, strict=True))
    for i, j in product(range(steps), repeat=2):
        dx, dy = replacements.get(6 * (i % 6) + j % 6, (0,0))
        x, y = (i-dx) % steps, (j-dy) % steps
        bounds = [(1, 0, Q(x, steps)), (-1, 0, -Q(x+1, steps)),
                  (0, 1, Q(y, steps)), (0, -1, -Q(y+1, steps))]
        for region in regions:
            cell = cut(region, bounds)
            if cell:
                result.append([(a+Q(i-x, steps), b+Q(j-y, steps)) for a,b in cell])
    return result


def slice_bound(polygons, normal):
    """Push forward triangle area by the linear form modulo one.

    For ordered projected vertices l <= m <= h the unwrapped density is
    linear on both [l,m] and [m,h], with peak 2*area/(h-l). Equal end
    vertices give one nonempty branch. We sum each branch as affine events.
    """
    u, v = normal
    assert gcd(u, v) == 1
    events = {Q(0): [Q(0), Q(0)], Q(1): [Q(0), Q(0)]}
    def branch(l, h, y0, y1):
        if l == h:
            return
        a = (y1-y0)/(h-l)
        for k in range(floor(l), ceil(h)):
            p, q = max(Q(0), l-k), min(Q(1), h-k)
            if p >= q:
                continue
            b = y0+a*(k-l)
            for at, sign in [(p, 1), (q, -1)]:
                changes = events.setdefault(at, [Q(0), Q(0)])
                changes[0] += sign*a
                changes[1] += sign*b
    for poly in polygons:
        for j in range(1, len(poly)-1):
            tri = [poly[0], poly[j], poly[j+1]]
            size = area(tri)
            if size == 0:
                continue
            assert size > 0
            l,m,h = sorted(u*x+v*y for x,y in tri)
            peak = 2*size/(h-l)
            branch(l,m,0,peak)
            branch(m,h,peak,0)
    a = b = total = excess = Q(0)
    knots = sorted(events)
    for l,h in zip(knots, knots[1:]):
        da,db = events[l]
        a += da
        b += db
        left, right = a*l+b, a*h+b
        assert min(left, right) >= 0 and max(left, right) <= 1
        total += (h-l)*(left+right)/2
        lo,hi = sorted((left-Q(1,2), right-Q(1,2)))
        if lo >= 0:
            excess += (h-l)*(lo+hi)/2
        elif hi > 0:
            excess += (h-l)*hi**2/(2*(hi-lo))
    assert total == sum(map(area, polygons))
    return total-excess, excess


def survey(source, dest):
    data = json.loads(source.read_text())
    entries = data.get("survivors",data.get("winners"))
    normals = [(1,1)]
    result = []
    for obj in entries:
        windows = obj.get("win",obj.get("windows"))
        shifts = obj["shifts"] if "shifts" in obj else [obj["shift"]] * len(windows)
        polygons = splice(Q(0), shifts, windows)
        gross = sum(map(area, polygons))
        if "limiting_gain_units" in obj:
            assert gross == Q(7,24) + Q(obj["limiting_gain_units"],576)
        bound, normal = min((slice_bound(polygons, n)[0], n) for n in normals)
        result.append(dict(windows=windows, shifts=shifts, mass=obj.get("multiplicity",1),
                           gross=str(gross), upper=str(bound)))
    dest.write_text(json.dumps(result, separators=(",",":"))+"\n")
    print("Polygons allowing arbitrary deletions at every point:", len(result))
    print("Exact surplus upper bounds", Counter(str(Q(r["upper"])-Q(7,24)) for r in result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--survey", nargs=2, type=Path, metavar=("SURVIVORS","OUT"))
    args = parser.parse_args()
    if args.survey:
        survey(*args.survey)
        return
    for eps in [Q(0), Q(1,10000)]:
        polygons = splice(eps)
        total = sum(map(area, polygons))
        scores = sorted((slice_bound(polygons, (u,v))[0], (u,v))
                        for u in range(4) for v in range(-3,4)
                        if gcd(u,v) == 1 and (u > 0 or v > 0))
        print("epsilon", eps, "area", total, "surplus", total-Q(7,24))
        for bound, normal in scores[:3]:
            print("normal", normal, "upper", bound, "forced deletion", total-bound)


if __name__ == "__main__":
    main()
