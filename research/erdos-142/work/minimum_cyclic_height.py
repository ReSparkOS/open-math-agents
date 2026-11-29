"""Decide a proposed integer height cap and compute its minimum on success.

For the odd cyclic modulus in a supplied certificate, reverse the height.
Every midpoint y must then reach ceil((g(x)+g(z)+1)/2). Iterate these lower
bounds starting at zero. All updates are monotone and coordinatewise
unavoidable. Crossing the cap certifies infeasibility, and a fixed point
attains the least possible cap. The input height provides a default upper bound.
"""
import argparse
import json
from pathlib import Path
import numpy as np


def minimum_cap(record, cap):
    m = record["modulus"]
    points = record["residues"]
    assert m % 2 and len(set(points)) == len(points) and all(0 <= x < m for x in points)
    assert 0 <= cap < 2**60
    index = {x: i for i, x in enumerate(points)}
    left, right, starts, active = [], [], [], []
    for i, y in enumerate(points):
        start = len(left)
        for j, x in enumerate(points):
            z = (2*y-x) % m
            if x < z and z in index:
                left.append(j)
                right.append(index[z])
        if len(left) > start:
            starts.append(start)
            active.append(i)
    g = np.zeros(len(points), dtype=np.int64)
    left = np.array(left, dtype=int)
    right = np.array(right, dtype=int)
    updates = 0
    while left.size:
        required = np.maximum.reduceat((g[left] + g[right] + 2) // 2, starts)
        new = np.maximum(g[active], required)
        if np.array_equal(g[active], new):
            break
        g[active] = new
        updates += 1
        if max(new) > cap:
            return dict(modulus=m, size=len(points), cap=cap, feasible=False, sweeps=updates)
    H = int(g.max())
    h = H - g
    for k, mid in enumerate(active):
        end = starts[k+1] if k+1 < len(starts) else len(left)
        sl = slice(starts[k],end)
        assert np.all(h[left[sl]] + h[right[sl]] >= 2*h[mid]+1)
    return dict(modulus=m, size=len(points), cap=cap, feasible=True,
                minimum=H, height_cap=H, sweeps=updates, residues=points, heights=h.tolist())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    p.add_argument("--cap", type=int)
    args = p.parse_args()
    rec = json.loads(args.certificate.read_text(encoding="utf-8-sig"))
    limit = rec["height_cap"] if args.cap is None else args.cap
    print(json.dumps(minimum_cap(rec, limit)))
