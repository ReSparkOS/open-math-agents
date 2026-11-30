"""Probe unrestricted unit-row feasibility over the integers or rationals."""
import argparse
import sys
from pathlib import Path

local_dep = Path(__file__).parent / "phase50deps"
if local_dep.is_dir():
    sys.path.insert(0, str(local_dep))
import z3


def check(size, target, domain, timeout):
    make = z3.Int if domain == "integer" else z3.Real
    f = [make(f"h{i}") for i in range(size)]
    rows = [f[x]+f[z]-2*f[(x+z)//2]
            for x in range(size) for z in range(x+2, size, 2)]
    solver = z3.Solver()
    solver.set(timeout=timeout)
    solver.add(f[0] == 0, f[1] == 0, *(v != 0 for v in rows))
    solver.add(z3.PbGe([(v == 1, 1) for v in rows], target))
    result = solver.check()
    print(size, target, domain, result, flush=True)
    if result == z3.sat:
        print([str(solver.model().eval(v)) for v in f], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("size", type=int)
    p.add_argument("target", type=int)
    p.add_argument("domain", choices=["integer","rational"])
    p.add_argument("--timeout", type=int, default=25000)
    v = p.parse_args()
    check(v.size, v.target, v.domain, v.timeout)
