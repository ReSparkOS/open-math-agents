"""Exact small maxima of rounded-midpoint counts; no diameter assumption.

Requires z3-solver (Python). Run python phase40_unbounded_midpoints.py [max_size].
Witnesses are just starting lower bounds; the solver proves the next count impossible.
"""
import sys
from itertools import combinations
import z3


def count(points):
    sites = set(points)
    assert len(sites) == len(points)
    assert all((x + z) % 2 or (x + z) // 2 not in sites for x, z in combinations(points, 2))
    return sum((x + z) % 2 == 1 and (x + z) // 2 in sites for x, z in combinations(points, 2))


def model(size):
    a = [z3.Int(f"a{i}") for i in range(size)]
    solver = z3.Solver()
    solver.add(a[0] == 0)
    solver.add(*[u < v for u, v in zip(a, a[1:])])
    edges = []
    for i, j in combinations(range(size), 2):
        mids = [a[i] + a[j] - 2 * a[h] for h in range(i, j)]
        solver.add(*[r != 0 for r in mids[1:]])
        edge = z3.Bool(f"edge{i}_{j}")
        solver.add(edge == z3.Or(*[r == 1 for r in mids]))
        edges.append(edge)
    return solver, a, edges


def maximum(size, seed):
    solver, a, edges = model(size)
    witness = tuple(seed)
    best = count(witness)
    while True:
        solver.push()
        solver.add(z3.PbGe([(e, 1) for e in edges], best + 1))
        result = solver.check()
        if result == z3.unsat:
            print(f"m={size} W={best} witness={witness} better=unsat", flush=True)
            return
        if result != z3.sat:
            raise RuntimeError(solver.reason_unknown())
        assignment = solver.model()
        witness = tuple(assignment.eval(v).as_long() for v in a)
        solver.pop()
        new_best = count(witness)
        assert new_best > best
        best = new_best


if __name__ == "__main__":
    witnesses = {
        2: (0,1), 3: (0,1,3), 4: (0,1,3,4), 5: (0,1,3,4,9),
        6: (0,4,6,7,9,13), 7: (0,4,6,7,9,13,15),
        8: (0,4,6,7,9,13,15,27), 9: (0,4,6,7,9,13,15,16,27),
        10: (0,4,6,7,9,13,15,16,27,29),
    }
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    for size in range(first, last + 1):
        maximum(size, witnesses.get(size, [3**j - 1 for j in range(size)]))

