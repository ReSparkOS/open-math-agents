"""Optimize one-bit circle lifts on two successive pixel scales, exactly."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


@lru_cache(maxsize=None)
def numer(side, bits):
    """Haar progression mass times 4*side**2, with independent endpoints."""
    occupied = tuple(indices(bits))
    total = 0
    for i in occupied:
        for j in occupied:
            for lift in (0, side):
                a = i+j+lift
                total += ((bits >> ((a//2) % side)) & 1)
                total += ((bits >> (((a+1)//2) % side)) & 1)
    return total


def lifts(side, base):
    """Fix the tag over zero to zero by half-circle translation."""
    others = base ^ 1
    flip = others
    while True:
        yield (base ^ flip) | (flip << side)
        if flip == 0:
            return
        flip = (flip-1) & others


def subsets(side, k):
    for rest in combinations(range(1, side), k-1):
        yield 1+sum(1 << i for i in rest)


def ratio(side, count, k):
    return F(side*count, 4*k**3)


def unrestricted(side, k):
    return min((numer(side, x), x) for x in subsets(side, k))


def first_and_second(side, k):
    """Among paths with strict decreases at both steps, minimize final mass."""
    good = None
    ties = 0
    first_best = unrestricted(side, k)
    branch_best = None
    for a in subsets(side, k):
        na = numer(side, a)
        bs = list(lifts(side, a))
        weights = [numer(2*side, b) for b in bs]
        # An independent bit for each WHOLE pixel causes a positive diagonal cost.
        lonely = sum(not (a >> ((i+side//2) % side) & 1) for i in indices(a))
        assert F(sum(weights),len(bs))*2 == na + 2*lonely
        for b, nb in zip(bs, weights):
            if 2*nb >= na:
                continue
            for c in lifts(2*side, b):
                nc = numer(4*side, c)
                if 2*nc >= nb:
                    continue
                row = nc, nb, na, a, b, c
                if good is None or row < good:
                    good = row
                if na == first_best[0] and (branch_best is None or row < branch_best):
                    branch_best = row
                ties += 1
    return good, branch_best, ties


def run(side, k):
    def show(row):
        if row is None:
            return "none"
        c,b,a,am,bm,cm = row
        values = [ratio(q,n,k) for q,n in zip((side,2*side,4*side),(a,b,c))]
        return f"{' -> '.join(map(str,values))}; masks {hex(am)}, {hex(bm)}, {hex(cm)}"
    print(f"base {side}, occupied {k}")
    print("unrestricted minima:", *[ratio(q,unrestricted(q,k)[0],k)
                                     for q in (side,2*side,4*side)])
    best, starting_optimal, number = first_and_second(side,k)
    print("strict two-drop paths with specified origin:",number)
    print("smallest final ratio on a two-drop path:",show(best))
    print("smallest final ratio from an unrestricted initial minimizer:",show(starting_optimal))
    numer.cache_clear()


if __name__ == "__main__":
    for side, k in [(6,3),(6,4),(6,5),(8,4),(8,5),(8,6)]:
        run(side,k)
