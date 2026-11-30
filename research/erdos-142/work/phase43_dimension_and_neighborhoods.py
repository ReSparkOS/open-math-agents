"""Exact finite checks of the sphere-span, packing, and probe arguments."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def is_cap(values):
    return all(a + b != 2 * c for a, b in combinations(values, 2) for c in values)


def overlaps():
    count = 0
    tight = 0
    for z_values in combinations(range(9), 3):
        if not is_cap(z_values):
            continue
        for x_values in combinations(range(5), 3):
            for y_values in combinations(range(5), 3):
                neighbors = {y: {x for x in x_values if x + y in z_values} for y in y_values}
                outputs = {y: {x + y for x in neighbors[y]} for y in y_values}
                for y, w in combinations(y_values, 2):
                    common = len(outputs[y] & outputs[w])
                    distinct = len(neighbors[y] ^ neighbors[w])
                    assert common <= distinct
                    tight += common == distinct and common > 0
                    count += 1
    return count, tight


def affine_rank(points):
    # Append 1, so the empty set has affine basis size zero.
    basis = {}
    for point in points:
        row = list(map(Fraction, (*point, 1)))
        for column, pivot in sorted(basis.items()):
            factor = row[column]
            row = [a - factor*b for a, b in zip(row, pivot)]
        if any(row):
            column = next(i for i, a in enumerate(row) if a)
            basis[column] = [a / row[column] for a in row]
    return len(basis)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sample_spans(left, right, target, r):
    neighbors = {y: {x for x in left if add(x, y) in target} for y in right}
    k = max(affine_rank(sites) for sites in neighbors.values())
    loss = 0
    trials = 0
    for sample in product(left, repeat=r):
        groups = defaultdict(list)
        for y, sites in neighbors.items():
            indices = []
            basis = []
            for i, x in enumerate(sample):
                if x in sites and affine_rank([*basis, x]) > len(basis):
                    basis.append(x)
                    indices.append(i)
            span_sites = {x for x in left if affine_rank([*basis, x]) == len(basis)}
            loss += len(sites - span_sites)
            if basis:
                groups[tuple(indices)].append((y, span_sites))
        for group in groups.values():
            checked = set()
            for y, sites in group:
                assert sites == group[0][1]
                for x in sites:
                    z = add(x, y)
                    assert z not in checked
                    checked.add(z)
            assert len(checked & target) <= len(target)
        trials += 1
    assert (r + 1)*loss <= k * len(left)*len(right)*trials
    return (sum(map(len, neighbors.values())), k, trials, Fraction(loss, trials))


def probe_test(v):
    # Integer tags with a radix large enough for sums and midpoint comparisons.
    old_x = {0, 1, 3, 4, 9}
    old_y = {0, 1, 4, 9, 10}
    old_z = {1, 4, 9, 10, 13}
    old_score = sum(x+y in old_z for x in old_x for y in old_y)
    popular = [y for y in sorted(old_y)
               if 2*len(old_y)*sum(x+y in old_z for x in old_x) >= old_score]
    assert len(popular) >= 2**v
    tags = [100**i for i in range(1, v+1)]
    x_set = old_x | set(tags)
    y_set = old_y.copy()
    z_set = old_z | {tag+y for mask, y in enumerate(popular[:2**v])
                     for i, tag in enumerate(tags) if mask & (1 << i)}
    next_power = v+1
    for role in (x_set, y_set):
        while len(role)<len(z_set):
            role.add(100**next_power)
            next_power += 1
    assert all(is_cap(role) for role in (x_set, y_set, z_set))
    hits = sum(x+y in z_set for x in x_set for y in y_set)
    assert hits == old_score + v * 2**(v-1)
    for mask, y in enumerate(popular[:2**v]):
        trace = sum(1 << i for i, tag in enumerate(tags) if tag+y in z_set)
        assert trace == mask
        assert 2*len(y_set)*sum(x+y in z_set for x in x_set) >= hits
    return len(z_set), hits, 2**v


if __name__ == "__main__":
    pairs, tight = overlaps()
    print(f"column-pair inequalities verified={pairs}, positive tight cases={tight}")
    # Binary cube about (1/2,1/2,1/2), with the five-site maximizer.
    def digits(value):
        return tuple((value//3**i) % 3 for i in range(3))
    roles = [list(map(digits, labels)) for labels in
             ((0,1,3,4,9), (0,1,4,9,10), (1,4,9,10,13))]
    print("cube (rows, max basis size, samples, expected loss):",
          sample_spans(roles[0], roles[1], set(roles[2]), 3))
    # The three collinear points in the left input preclude a sphere.
    print("off-sphere input:", sample_spans(
        [(0,0),(1,0),(2,0),(0,1)], [(0,0),(-1,0),(0,-1),(-1,-1)],
        {(0,0),(1,0),(1,1),(0,1)}, 3))
    print("shattering probes (sites, rows, traces):", probe_test(2))
