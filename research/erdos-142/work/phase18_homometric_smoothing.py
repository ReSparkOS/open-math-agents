"""Exact F19 witness, conditional collision identities and prime-minimality."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations


def rotate(mask, d, prime):
    d %= prime
    return ((mask << d) & ((1 << prime)-1)) | (mask >> (prime-d))


def step_data(mask, prime):
    copies = [rotate(mask, d, prime) for d in range(prime)]
    pairs = tuple((mask & copies[d]).bit_count() for d in range(1, (prime+1)//2))
    triples = tuple((mask & copies[d] & copies[-d]).bit_count() for d in range(1, (prime+1)//2))
    return pairs, triples


def mask(points):
    return sum(1 << x for x in points)


def minimality(prime):
    # Translate a nonempty candidate to contain 0. Any AP-free candidate has
    # at most (p+1)/2 points, by reflection in any member.
    profile = {}
    for k in range(3, (prime+1)//2+1):
        for tail in combinations(range(1,prime),k-1):
            pair, triple = step_data(1 | mask(tail), prime)
            key = k, pair
            count = sum(triple)
            low, high = profile.get(key,(count,count))
            profile[key] = min(low,count), max(high,count)
    mixed = {key: hi for key,(lo,hi) in profile.items() if lo == 0 < hi}
    assert len(mixed) == (3 if prime == 19 else 0)
    if mixed:
        assert {(key[0],hi) for key,hi in mixed.items()} == {(6,6)}
    return len(mixed)


def conditional_levels(points, prime):
    increments = range(1,prime)
    levels = [[set(increments)],
              [{1,prime-1},set(range(2,prime-1))],
              [{d,prime-d} for d in range(1,(prime+1)//2)]]
    # Symmetric, nonuniform weights also test the conditioning convention.
    weights = {d: min(d,prime-d) for d in increments}
    normalizer = prime*sum(weights.values())
    C = F(sum(weights[d] for y in points for d in increments if (y+d)%prime in points),normalizer)
    T = F(sum(weights[d] for y in points for d in increments
              if (y+d)%prime in points and (y-d)%prime in points),normalizer)
    alpha = F(len(points),prime)
    data = []
    previous = None
    for partition in levels:
        values = {}
        K, L, gap = F(0), F(0), F(0)
        for cell in partition:
            denom = sum(weights[d] for d in cell)
            for y in points:
                density = F(sum(weights[d] for d in cell if (y+d)%prime in points),denom)
                for d in cell:
                    values[y,d] = density
                    w = F(weights[d],normalizer)
                    K += w*density**2
                    L += w*max(0,2*density-1)
                    if previous is not None:
                        gap += w*(density-previous[y,d])**2
        if data:
            assert K-data[-1][0] == gap and L >= data[-1][1]
        data.append((K,L))
        previous = values
    last = data[-1][0]
    assert 2*last-C == T == data[-1][1]
    for K,L in data:
        assert 0 <= L <= T and (T-L)**2 <= alpha*(last-K)
    return C,T,data


if __name__ == "__main__":
    A = {0,9,11,12,16,17}
    B = {0,1,2,4,7,12}
    ca,ta = step_data(mask(A),19)
    cb,tb = step_data(mask(B),19)
    assert ca == cb == (2,2,2,1,2,1,2,2,1)
    assert all(x == 0 for x in ta) and tb == (1,1,1,0,1,0,1,1,0)
    assert len(A)+2*sum(ta) == 6 and len(B)+2*sum(tb) == 18
    print("F19 overlaps d=1,...,9:",ca)
    print("F19 centered progression counts d=1,...,9:",ta,tb)
    for name,points in [("A",A),("B",B)]:
        c,t,values = conditional_levels(points,19)
        print(f"{name} nonuniform-kernel C={c}, T={t}")
        print("  successive (K,L):", " ".join(f"({k},{l})" for k,l in values))
    fibre = Counter(sum(step_data(mask(s),19)[1]) for s in combinations(range(19),6)
                    if step_data(mask(s),19)[0] == ca)
    assert fibre == {0:19,6:38}
    print("Sets with displayed pair profile, by unordered proper progression count:",dict(fibre))
    for prime in [3,5,7,11,13,17,19]:
        print(f"prime={prime} mixed profiles={minimality(prime)}")
