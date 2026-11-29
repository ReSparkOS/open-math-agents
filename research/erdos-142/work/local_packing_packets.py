"""Exact finite checks for the packets 13*C + {0,1,2}.

Check every arithmetic window of at least seven sites and every dimension.
Step lists are sorted because permuting them leaves a cube unchanged.
"""
from functools import lru_cache
from itertools import combinations


def ap_free(points):
    return all(2*b-a not in points for a, b in combinations(sorted(points), 2))


@lru_cache(maxsize=40000)
def violation(bits, length, min_step=1, weight=1, step_sum=0):
    if weight * bits.bit_count() > length + step_sum:
        return ()
    for h in range(min_step, bits.bit_length()):
        starts = bits & (bits >> h)
        if starts:
            starts >>= (starts & -starts).bit_length()-1
            tail = violation(starts, length, h, 3*weight, step_sum+h)
            if tail is not None:
                return (h,) + tail
    return None


def violating_window(points, min_length=7):
    last = max(points)
    for stride in range(1, last//(min_length-1)+1):
        for start in range(last-(min_length-1)*stride+1):
            bits = 0
            for j, x in enumerate(range(start, last+1, stride)):
                bits |= (x in points) << j
                if j+1 >= min_length and bits:
                    trimmed = bits >> ((bits & -bits).bit_length()-1)
                    witness = violation(trimmed, j+1)
                    if witness is not None:
                        return start, stride, j+1, witness
    return None


def packets(C, spacing):
    return {spacing*c+j for c in C for j in range(3)}


if __name__ == "__main__":
    count = 0
    for mask in range(1, 1<<5):
        C = {i for i in range(5) if mask >> i & 1}
        if ap_free(C):
            A = packets(C, 13)
            assert violating_window(A) is None, C
            count += 1
    print(f"All {count} nonempty progression-free subsets of [0,5) passed.")
    for m in range(5, 13):
        A = packets({0, 1}, m)
        assert 3**2 * 2 > (m+3)+2
        assert violating_window(A) is not None
    print("Spacings 5 through 12 fail for C={0,1} and steps (1,1).")
    assert violation(0b111, 6, 1, 1, 0) == (1, 1)
    assert violation(0b111, 7, 1, 1, 0) is None
    print("One three-point packet fails at length 6 and passes at length 7.")
