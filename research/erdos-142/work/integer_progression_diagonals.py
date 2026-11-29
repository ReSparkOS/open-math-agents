"""Projection of low-total-degree integer progression tensors onto their diagonals.

All permitted off-diagonal values and all diagonal values are free. At each
degree the output reports the dimension of the possible diagonal functions,
and exactly which positions are nonzero in at least one of those functions.
Equations and ranks are over F3.
"""
import argparse
import json
from itertools import product

import numpy as np

from integer_progression_degree import Equations, bitset, groups, interpolation


def diagonal_basis(equations, offset, size):
    """The leading columns are off-diagonal, so the trailing echelon system
    contains every constraint on the diagonal. Solve it by back substitution.
    """
    rows = {k-offset: (a >> offset, b >> offset)
            for k, (a, b) in equations.rows.items() if k >= offset}
    free = [i for i in range(size) if i not in rows]
    basis = np.zeros((size, len(free)), dtype=np.int32)
    for j, i in enumerate(free):
        basis[i, j] = 1
    for i in sorted(rows, reverse=True):
        ones, twos = rows[i]
        for j in range(i+1, size):
            coefficient = (ones >> j & 1) + 2*(twos >> j & 1)
            if coefficient:
                basis[i] -= coefficient*basis[j]
        basis[i] %= 3
    return basis


def spectrum(d, model):
    n = 3**d
    entries = groups(n, model)
    x, y, z = np.array([t for g in entries for t in g], dtype=np.int32).T
    basis, weights = interpolation(d)
    offset = len(entries)
    equations = Equations(offset+n)
    levels = [[] for _ in range(6*d+1)]
    for a,b,c in product(range(n), repeat=3):
        levels[weights[a]+weights[b]+weights[c]].append((a,b,c))
    for degree in range(6*d,-1,-1):
        diag = diagonal_basis(equations, offset, n)
        active = np.flatnonzero(diag.any(axis=1)).tolist()
        yield {"digits": d, "model": model, "degree": degree,
               "dimension": diag.shape[1], "active": active}
        if not active:
            break
        for a,b,c in levels[degree]:
            off = basis[a,x]*basis[b,y]*basis[c,z]
            if model == "symmetric":
                off = off.reshape(-1,6).sum(axis=1)
            values = np.concatenate((off,basis[a]*basis[b]*basis[c]))%3
            assert equations.add(bitset(values==1), bitset(values==2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int)
    parser.add_argument("--model", choices=["ordered","unordered","symmetric"], default="unordered")
    args = parser.parse_args()
    for item in spectrum(args.digits,args.model):
        print(json.dumps(item),flush=True)
