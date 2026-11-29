"""Exhaust the short-window part of the 19*C+{0,1,2} packing argument.

Only use a necessary condition on C: four consecutive occupied high digits
in an arithmetic window are forbidden. All shorter-window patterns in the
construction are therefore contained in at least one of the masks tested.
"""
from itertools import product
from local_packing_packets import violation


def allowed_residues():
    return {tuple(sorted((a, (a+h) % 19, (a+2*h) % 19)))
            for a in range(19) for h in range(1, 19)}


def maximal_masks(group):
    mask = sum(1 << i for i in group)
    if len(group) < 4:
        return [mask]
    assert len(group) == 4
    return [mask ^ (1 << i) for i in group]


def check_short_windows():
    count = 0
    for length in range(7, 63):
        seen = set()
        for residues in allowed_residues():
            options = [maximal_masks(range(j, length, 19)) for j in residues]
            for x, y, z in product(*options):
                bits = x | y | z
                if bits:
                    bits >>= (bits & -bits).bit_length()-1
                if bits in seen:
                    continue
                seen.add(bits)
                witness = violation(bits, length)
                assert witness is None, (length, residues, bits, witness)
        count += len(seen)
    return count


if __name__ == "__main__":
    for p in range(2, 20):
        length = 2*p+3
        assert (81 <= length+2*p+2) == (p == 19)
    print(check_short_windows(), "translation-normalized masks passed in lengths 7 through 62.")
