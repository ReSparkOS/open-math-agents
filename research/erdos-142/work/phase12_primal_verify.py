"""Uniform rational certificate and exact full quadratic Gram checks at sample primes."""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod


R = 10_000
RHO = Q(1, R)
COEFFICIENTS = {0: 2, -1: 2, 1: 2, -2: -1, 2: -1}  # twice the Fourier coefficients


def subsets(items):
    for j in range(len(items) + 1):
        yield from combinations(items, j)


FOURIER = {
    s: [(k, 2**(4-s) * prod(COEFFICIENTS[t] for t in k))
        for k in product(COEFFICIENTS, repeat=s) if sum(k) == 0]
    for s in range(5)
}


class Model:
    def __init__(self, prime):
        self.p = prime
        self.signatures = {n*pow(e, -1, prime) % prime
                           for n in range(-6, 7) for e in (1, 2)}

    @lru_cache(None)
    def raw(self, sites):
        """Sixteen times the raw moment divided by rho^|sites|."""
        return sum(weight for freqs, weight in FOURIER[len(sites)]
                   if sum(i*k for i, k in zip(sites, freqs)) % self.p == 0)

    def progression(self, sites):
        for x, y in combinations(sites, 2):
            middle = (x+y)*pow(2, -1, self.p) % self.p
            if middle in sites:
                return x, middle, y
        return None

    @lru_cache(None)
    def repaired(self, sites):
        return 0 if self.progression(sites) else self.raw(sites)

    def local_checks(self):
        # The affine group is transitive on ordered pairs, so testing all sets
        # containing 0,1 covers every pattern of size two, three or four.
        changes = 0
        minimum_scaled_local_mass = 16 * R**4
        for suffix in combinations(range(2, self.p), 2):
            sites = (0, 1, *suffix)
            for sub in subsets(sites):
                row = self.progression(sub)
                value = self.raw(sub)
                if not row:
                    assert 16 <= value <= 16*256
                elif len(sub) == 3:
                    assert value == 0
                elif value:
                    x, y, z = row
                    extra, = set(sub) - set(row)
                    ratio = (extra-x) * pow(y-x, -1, self.p) % self.p
                    assert ratio in self.signatures
                    changes += 1
            mass_sum = 0
            for selected in subsets(sites):
                rest = tuple(x for x in sites if x not in selected)
                mass = 0
                for added in subsets(rest):
                    sup = tuple(sorted(selected + added))
                    mass += (-1)**len(added) * self.repaired(sup) * R**(4-len(sup))
                assert mass >= 0
                mass_sum += mass
                if mass:
                    minimum_scaled_local_mass = min(minimum_scaled_local_mass, mass)
            assert mass_sum == 16 * R**4
        assert changes <= 312
        return changes, minimum_scaled_local_mass

    @lru_cache(None)
    def centered(self, indices):
        """Exact 16 R^4 times L[product of (X_i-rho)], with repeated indices."""
        total = 0
        for selected in subsets(indices):
            sites = tuple(sorted(set(selected)))
            excluded = len(indices) - len(selected)
            total += ((-1)**excluded * self.repaired(sites)
                      * R**(4 - excluded - len(sites)))
        return total

    def full_gram(self):
        basis = [(), *((i,) for i in range(self.p)), *combinations(range(self.p), 2)]
        row_radius = [0] * len(basis)
        diagonal = [0] * len(basis)
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            value = self.centered(tuple(sorted(basis[i] + basis[j])))
            if i == j:
                diagonal[i] = value
            else:
                row_radius[i] += abs(value)
                row_radius[j] += abs(value)
        margin = min(d-r for d, r in zip(diagonal, row_radius))
        assert margin > 0
        return len(basis), Q(margin, 16 * R**4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exact-gram', action='store_true')
    options = parser.parse_args()
    assert Q(1, 4) - 540*RHO - 79_872*RHO**2 > 0
    assert 256 * ((1+RHO)**4-1) < 1
    assert RHO - Q(7, 2)*RHO**2 >= RHO/2 and 4*(1+4*RHO) <= 5
    print("Exact uniform quadratic margin coefficient:", Q(1, 4)-540*RHO-79_872*RHO**2)
    for p in (17, 23, 37, 101):
        model = Model(p)
        changes, local_min = model.local_checks()
        print(f"p={p}: {changes} repaired four-sets through pair 0,1;"
              f" minimum positive exact local mass {Q(local_min, 16*R**4)}")
        if options.exact_gram and p <= 37:
            size, bound = model.full_gram()
            print(f"  full {size}x{size} exact centered Gram: least diagonal margin {bound}")


if __name__ == "__main__":
    main()
