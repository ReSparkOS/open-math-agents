"""Exhaust the weighted deletion problem for progressions in residue classes."""
from itertools import combinations
from math import lcm, prod


def check(weights, length, prime_powers):
    sites = sorted(weights)
    site_set = set(sites)
    rows = []
    for start, second in combinations(sites, 2):
        step = second - start
        row = {start + i * step for i in range(length)}
        if row <= site_set:
            rows.append((step, row, min(weights[x] for x in row)))
    lhs = 1
    restricted_charge = 1
    deletions = {}
    for modulus, prime in prime_powers.items():
        edges = [row for step, row, _ in rows if step % modulus == 0]
        if not edges:
            best = 0
        else:
            best = min(sum(weights[x] for x in choice)
                       for size in range(len(sites) + 1)
                       for choice in combinations(sites, size)
                       if all(edge.intersection(choice) for edge in edges))
        charge = sum(cost for step, _, cost in rows if step % modulus == 0)
        assert best <= charge
        lhs *= prime ** best
        restricted_charge *= prime ** charge
        deletions[modulus] = best
    full_charge = prod(step ** cost for step, _, cost in rows)
    assert lhs <= restricted_charge <= full_charge
    return deletions


if __name__ == "__main__":
    # Exponentiating Lambda(6) gives 1, so this modulus tests deletion only.
    prime_powers = {2: 2, 3: 3, 4: 2, 5: 5, 6: 1, 7: 7, 8: 2}
    count = 0
    for mask in range(1, 1 << 9):
        sites = [j for j in range(9) if mask & (1 << j)]
        for q in (3, 4):
            for profile in ({j: 1 for j in sites},
                            {j: 1 + (3 * j + 1) % 4 for j in sites}):
                check(profile, q, prime_powers)
                count += 1
    print("nonempty subsets", 511, "weighted profile and arity tests", count)
    common_step = lcm(*range(1, 9))
    witness = dict.fromkeys([0, common_step, 2 * common_step], 1)
    losses = check(witness, 3, prime_powers)
    assert all(loss == 1 for loss in losses.values())
    for modulus in range(2, 9):
        assert len({x % modulus for x in witness}) == 1
    print("common spacing", common_step, "three points in interval", 2 * common_step + 1,
          "minimum points deleted", 1, "for all moduli 2 through 8")

