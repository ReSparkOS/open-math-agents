"""Exact torus progression masses for every subset of a 2-D pixel grid."""
from fractions import Fraction
from itertools import product
import argparse


def progression_counts(m):
    side = range(m)
    size = m*m
    counts = [0] * (1 << size)
    for x,y,k,l in product(side, repeat=4):
        mid = 1 << (m*y+x)
        for a,b,c,d in product((0,1), repeat=4):
            left = 1 << (m*((y-l-c)%m) + (x-k-a)%m)
            right = 1 << (m*((y+l+d)%m) + (x+k+b)%m)
            counts[mid|left|right] += 1
    # Subset sums: each term is counted on every superset of its three sites.
    for i in range(size):
        half = 1 << i
        for start in range(0, len(counts), 2*half):
            for j in range(start, start+half):
                counts[j+half] += counts[j]
    return counts


def components(mask,m):
    def count(line):
        return max(int(all(line)),sum(v and not line[j-1] for j,v in enumerate(line)))
    rows = [[bool(mask & (1 << (y*m+x))) for x in range(m)] for y in range(m)]
    return sum(map(count,rows)), sum(map(count,zip(*rows)))


def check(m):
    n,denom = m*m,16*m**4
    counts = progression_counts(m)
    best = {}
    for mask,total in enumerate(counts):
        k = mask.bit_count()
        if k not in best or total < best[k][0]:
            best[k] = total,mask
        if k:
            cx,cy = components(mask,m)
            # In dimension 2 the geometric lower bound is mu^3/(32*K1*K2).
            # Here mu=k/m², K1=cx/m, K2=cy/m, and Lambda=total/(16*m^4).
            assert 2*total*cx*cy >= k**3
        # Complement identity follows because each pair of positions is Haar-independent.
        assert counts[((1<<n)-1)^mask] == denom*(1-3*Fraction(k,n)+3*Fraction(k,n)**2)-total
    assert counts[-1] == denom
    print(f"m={m}, denominator={denom}, minima by cardinality 0..{n}:")
    print([best[k][0] for k in range(n+1)])
    print("First minimizing masks (row major, low bit at origin):")
    print([hex(best[k][1]) for k in range(n+1)])


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides",type=int,nargs="*",default=[3,4],choices=(2,3,4))
    for side in parser.parse_args().sides:
        check(side)

