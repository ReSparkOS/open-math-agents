"""Finite replay of adaptive thinning on affine orbit visits. Standard library only."""
from functools import lru_cache
from itertools import product

N = 11
lengths = (3, 4, 5, 6)


@lru_cache(None)
def max_cap(mask):
    """Find the largest ordinary-integer cap inside mask by branching on a row."""
    for step in range(1, (N + 1) // 2):
        triple = mask & (mask >> step) & (mask >> (2 * step))
        if triple:
            left = triple & -triple
            return max(max_cap(mask ^ (left << (j * step))) for j in range(3))
    return mask.bit_count()


def run(shape, exhaust, examples):
    sites = list(product(*(range(m) for m in shape)))
    index = {x: i for i, x in enumerate(sites)}
    size = len(sites)
    tables = {}
    for displacement in sites:
        tables[displacement] = [
            index[tuple((coordinate + shift) % period
                        for coordinate, shift, period in zip(x, displacement, shape))]
            for x in sites]
    def translated(mask, displacement):
        # Membership in the preimage under translation.
        return sum(1 << i for i, dest in enumerate(tables[displacement]) if mask >> dest & 1)

    supports = range(1, 1 << size) if exhaust else examples
    checks = orbit_choices = zero_variations = exact_union = 0
    for support in supports:
        alpha = support.bit_count()  # all Haar masses multiplied by size
        shifts = {t: translated(support, t) for t in sites}
        variation = [
            (shifts[tuple(int(i == j) for j in range(len(shape)))] & ~support).bit_count()
            for i in range(len(shape))]
        for beta in sites:
            masks = [0] * size
            for n in range(N):
                shift = tuple(n * v % period for v, period in zip(beta, shape))
                for i, dest in enumerate(tables[shift]):
                    if support >> dest & 1:
                        masks[i] |= 1 << n
            best_sum = sum(max_cap(mask) for mask in masks)
            assert sum(mask.bit_count() for mask in masks) == N * alpha
            orbit_choices += 1
            for step in (1, 2, 3):
                t = tuple(step * v % m for v, m in zip(beta, shape))
                arrival = (shifts[t] & ~support).bit_count()
                telescoped = sum(min(v, m-v) * change for v, m, change in zip(t, shape, variation))
                assert arrival <= telescoped
                zero_variations += arrival == 0
                for length in lengths:
                    cap = max_cap((1 << length) - 1)
                    full = sum(len(range(residue, N, step)) // length
                               for residue in range(min(step, N)))
                    remainder = N - full * length
                    union = 0
                    for j in range(length):
                        offset = tuple(j*v % m for v,m in zip(t,shape))
                        union |= shifts[offset]
                    assert union.bit_count() <= alpha + (length-1) * arrival
                    exact_union += (union.bit_count() == alpha + (length-1) * arrival and arrival > 0)
                    assert best_sum <= full * cap * union.bit_count() + remainder * alpha
                    assert remainder <= (length-1)*step
                    checks += 1
    print(shape, 'orbit/support choices', orbit_choices, 'pruning inequalities',checks,
          'zero arrival cases',zero_variations,'nonzero union equalities',exact_union)
    return checks


def check_window_encoding():
    """Every integer offset and both half-cell phases, for every cap through N=11."""
    trials = 0
    for n in range(1, N+1):
        period = 2*n
        for cap in range(1, 1 << n):
            if max_cap(cap) != cap.bit_count():
                continue
            hits_total = 0
            # The active half of every pixel; its other half has an empty mask.
            for offset in range(period):
                mask = sum(1 << j for j in range(n) if cap >> ((offset+j) % period) & 1)
                assert max_cap(mask) == mask.bit_count()
                hits_total += mask.bit_count()
                trials += 2
            assert hits_total == n*cap.bit_count()
            # Embedding each active site in an even half-cell creates exactly
            # one new arrival per occupied site under a one-half-cell shift.
            cells = sum(1 << (2*j) for j in range(n) if cap >> j & 1)
            assert ((cells << 1) & ~cells).bit_count() == cap.bit_count()
    print('encoded integer caps: offset/phase cases', trials)

if __name__ == '__main__':
    check_window_encoding()
    total = run((3,3),True,())
    total += run((7,),True,())
    # Cross-coupled, discontinuous finite voxel sets, with anisotropic period 5 by 7.
    shape = (5,7)
    points = list(product(range(5),range(7)))
    examples = [sum(1 << j for j,(x,y) in enumerate(points) if (x*x+c*x*y+y*y) % p < r)
                for p,c,r in ((5,1,2),(7,2,4),(11,3,6))]
    total += run(shape,False,examples)
    assert max_cap((1<<N)-1) == 6
    print('total exact inequalities',total,'r3(11)',max_cap((1<<N)-1))

