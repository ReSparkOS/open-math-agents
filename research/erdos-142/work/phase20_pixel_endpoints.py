"""Exact Haar 3-AP mass for all unions of a four-by-four torus grid."""
from itertools import product


def midpoint_cells(i, k, side):
    # For independent continuums in endpoint cells i and k, their local
    # coordinates sum to either [0,1) or [1,2), each with probability 1/2.
    # The two inverse branches of circle-doubling have equal weight.
    return [((i+k+lift*side+carry)//2) % side
            for lift, carry in product(range(2), repeat=2)]


def all_masses(side):
    count = side**2
    mass = [0] * (1 << count)
    # A given ordered triple of cells contributes whenever its set of indices
    # is contained in the chosen occupancy mask, including repeated indices.
    for x, z in product(range(count), repeat=2):
        xi, xj = divmod(x, side)
        zi, zj = divmod(z, side)
        endpoints = (1 << x) | (1 << z)
        for i, j in product(midpoint_cells(xi, zi, side), midpoint_cells(xj, zj, side)):
            mass[endpoints | (1 << (side*i+j))] += 1
    # Subset zeta transform of the coefficients gives all occupancy masses.
    for i in range(count):
        bit = 1 << i
        for block in range(0, 1 << count, bit*2):
            for missing in range(block, block+bit):
                mass[missing+bit] += mass[missing]
    assert mass[-1] == 16*side**4
    return mass


if __name__ == "__main__":
    m = 4
    masses = all_masses(m)
    full = len(masses)-1
    best = {}
    for mask, value in enumerate(masses):
        k = mask.bit_count()
        # Pairwise independence of the three torus sites determines the
        # complementary mask's count; this is independent of the cell weights.
        assert masses[full ^ mask]+value == 16*(m**4-3*m*m*k+3*k*k)
        if k not in best or value < best[k][0]:
            best[k] = (value, 1, mask)
        elif value == best[k][0]:
            best[k] = value, best[k][1]+1, best[k][2]
    print(f"mass denominator {16*m**4}; mask bit {m}*i+j labels cell (i,j)")
    print("cells minimum minimizers first-mask")
    for k, (value, number, mask) in sorted(best.items()):
        print(f"{k:2} {value:4} {number:5} {mask:04x}")
