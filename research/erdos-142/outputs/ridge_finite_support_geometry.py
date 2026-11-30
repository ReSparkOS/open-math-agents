"""Exact collar checks for snapping the first-ridge obstruction to a dyadic grid.

Run beside ridge_anchor_check.py and its inputs, or pass their directory.
The underlying checker also tests the original obstacle. Requires z3-solver.
"""
from pathlib import Path
import runpy
import sys

import z3

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
g = runpy.run_path(str(root / "ridge_anchor_check.py"))
Q, e, t, u, v = (g[key] for key in ("Q", "e", "t", "u", "v"))
dx, dy, x, y = (g[key] for key in ("dx", "dy", "x", "y"))
family, shifted, lift, segment = (g[key] for key in ("family", "shifted", "lift", "segment"))
L, H, s = g["L"], g["H"], g["s"]
domain = [0 < e, e <= Q("1/100000"), Q("7/50") <= t, t <= Q("3/20"),
          (L-s)*u == 2*(2*t+e-s), -e/100 <= dx, dx <= e/100,
          -e/100 <= dy, dy <= e/100]
checks = []

def check(name, claim, *extra):
    solver = z3.SolverFor("QF_NRA")
    solver.add(*domain, *extra, z3.Not(claim))
    result = solver.check()
    if result != z3.unsat:
        raise ValueError((name, result, solver.model() if result == z3.sat else solver.reason_unknown()))
    checks.append(name)

def tube(pt):
    return family(shifted(pt), Q(0))

check("nonvacuous unique interpolation parameter in (0,1)",
      z3.And(L-s > 0, 0 < 2*(2*t+e-s), 2*(2*t+e-s) < L-s, 0 < u, u < 1))
check("lower weight after dyadic rounding", u >= Q("3/5")+e/4096)
for k, point in g["seen"].items():
    check(("seed tree", k), tube(point))
for i, (anchor, spec) in enumerate(zip(g["anchors"], g["tree"]["anchors"])):
    endpoint = g["seen"][tuple(spec["one"])]
    reflected = tuple(2*a-b for a,b in zip(anchor, endpoint))
    (left,bottom), _, _, (right,top) = [g["seen"][tuple(k)] for k in spec["box"]]
    check(("box", i), tube((x,y)), left <= x, x <= right, bottom <= y, y <= top)
    check(("anchor", i), tube(anchor))
    check(("reflection inside box with room for snapping", i), z3.And(
        left + e/100 < reflected[0], reflected[0] < right - e/100,
        bottom + e/100 < reflected[1], reflected[1] < top - e/100))
    check(("reflection chord with room for snapping", i),
          endpoint[1] - reflected[1] > Q("1/2") + e/100)

check("top", tube(lift(t, H-2*e, 1)))
check("interior zero lift", tube(lift(*segment(u), 0)))
check("whole odd segment", tube(lift(*segment(v), 1)), 0 <= v, v <= 1)
first = lift(t,H-2*e,1)
following = lift(s,H-2*e,1)
remote = lift(*segment(Q(1)),1)
middle = lift(*segment(u),0)
check("two anchor identities", z3.And(
    g["anchors"][0][0] == 2*first[0]-middle[0]-1,
    g["anchors"][0][1] == 2*first[1]-middle[1],
    *[a == 2*b-c for a,b,c in zip(g["anchors"][1],remote,following)]))
print(f"PASS: {len(checks)} universally quantified collar and snapping checks.")
