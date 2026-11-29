"""Minimum F3 polynomial degree for tensors supported on true integer 3-APs.

Each argument is written in d ternary digits. The diagonal is fixed to one.
Off-diagonal coefficients of the *values* are free on the permitted triples.
Every function on F3^(3d) has a unique reduced polynomial (degrees per
variable at most two). Its coefficient equations are solved exactly over F3.
"""
import argparse
from itertools import permutations, product

import numpy as np


class Equations:
    """Row echelon form over F3, using two disjoint bitsets for a row."""
    def __init__(self, variables):
        self.variables = variables
        self.rows = {}

    def add(self, ones, twos):
        while ones or twos:
            active = ones | twos
            bit = active & -active
            pivot = bit.bit_length()-1
            if pivot == self.variables:
                return False
            previous = self.rows.get(pivot)
            if previous is None:
                self.rows[pivot] = (ones,twos) if ones & bit else (twos,ones)
                return True
            a, b = previous
            if ones & bit:
                a, b = b, a
            occupied = a | b
            ones, twos = ((ones & ~occupied) | (a & ~active) | (twos & b),
                          (twos & ~occupied) | (b & ~active) | (ones & a))
        return True

    def solution(self):
        ones = twos = 0
        rhs_bit = 1 << self.variables
        for pivot, (a,b) in sorted(self.rows.items(),reverse=True):
            known = (a & ones).bit_count()+(b & twos).bit_count()
            known -= (a & twos).bit_count()+(b & ones).bit_count()
            value = (bool(a & rhs_bit)-bool(b & rhs_bit)-known) % 3
            if value == 1:
                ones |= 1 << pivot
            if value == 2:
                twos |= 1 << pivot
        return [(ones >> i & 1) + 2*(twos >> i & 1) for i in range(self.variables)]


def bitset(array):
    return int.from_bytes(np.packbits(array,bitorder="little").tobytes(),"little")


def groups(n, model):
    entries = []
    for h in range(1,(n+1)//2):
        for a in range(n-2*h):
            triple = (a,a+h,a+2*h)
            if model == "symmetric":
                entries.append(list(permutations(triple)))
            else:
                allowed = (triple, triple[::-1]) if model == "ordered" else permutations(triple)
                entries.extend([[t] for t in allowed])
    return entries


def interpolation(d):
    n = 3**d
    digits = (np.arange(n)[:,None]//(3**np.arange(d))[None,:])%3
    # basis[e,x] is the coefficient of the degree-e digit monomial in 1_at_x.
    single = np.array([[1,0,0],[0,2,1],[2,2,2]], dtype=np.int16)
    basis = np.prod(single[digits[:,None,:],digits[None,:,:]], axis=2, dtype=np.int64)%3
    return basis.astype(np.int16), digits.sum(axis=1)


def solve(d, model):
    n = 3**d
    entries = groups(n,model)
    coordinates = np.array([g for group in entries for g in group],dtype=np.int32).T
    basis, weights = interpolation(d)
    count = len(entries)
    equations = Equations(count)
    rhs_bit = 1 << count
    exponents = [[] for _ in range(6*d+1)]
    for a,b,c in product(range(n),repeat=3):
        exponents[weights[a]+weights[b]+weights[c]].append((a,b,c))
    x,y,z = coordinates
    def row(a,b,c):
        left = basis[a,x]*basis[b,y]*basis[c,z]
        if model == "symmetric":
            left = left.reshape(-1,6).sum(axis=1)
        rhs = -int((basis[a]*basis[b]*basis[c]).sum()) % 3
        return left%3, rhs
    for degree in range(6*d,-1,-1):
        before = equations.rows.copy()
        for triple in exponents[degree]:
            values, rhs = row(*triple)
            one = bitset(values==1) | (rhs_bit if rhs==1 else 0)
            two = bitset(values==2) | (rhs_bit if rhs==2 else 0)
            if not equations.add(one,two):
                equations.rows = before
                solution = np.array(equations.solution(),dtype=np.int32)
                for higher in range(degree+1,6*d+1):
                    for t in exponents[higher]:
                        vals, rhs2 = row(*t)
                        assert int(vals@solution)%3 == rhs2
                return degree, count, len(before)
    raise AssertionError("A polynomial with nonzero diagonal cannot vanish everywhere")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int, nargs="+")
    parser.add_argument("--models", nargs="+", default=["ordered","symmetric","unordered"],
                        choices=["ordered","symmetric","unordered"])
    args = parser.parse_args()
    for d in args.digits:
        for model in args.models:
            degree, variables, rank = solve(d,model)
            print(f"d={d} model={model} degree={degree} variables={variables} "
                  f"rank_above_optimum={rank}",flush=True)
