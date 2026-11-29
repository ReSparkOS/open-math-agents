"""Short direct witness for the proper progression bound in powers of Z/4.

This file is standalone. The search, Lean file and Bellman table are unnecessary.
Each base and tag is encoded by four bits, in little-endian coordinate order.
"""
from collections import Counter
from itertools import product


MASKS = (65535,21849,13251,33825,61455,36873,12291,16385,
         255,165,195,129,5,9,1,279)
HEIGHTS = (15,14,13,9,12,8,7,6,11,5,4,3,2,1,0,10)


def block():
    result = {}
    for x in product(range(4), repeat=4):
        p = sum((a%2)*2**j for j,a in enumerate(x))
        v = sum((a//2)*2**j for j,a in enumerate(x))
        if MASKS[p] & (1 << v):
            result[x] = HEIGHTS[p]
    return result


def main():
    h = block()
    assert len(h) == 82 and min(h.values()) == 0 and max(h.values()) == 15
    for x in h:
        for y in h:
            z = tuple((2*m-a)%4 for m,a in zip(y,x))
            if z in h:
                assert h[x]+h[z]-2*h[y] >= int(x != z)
    counts = Counter(h.values())
    polynomial = [counts[k] for k in range(16)]
    print("One-block height counts:", polynomial)
    layer = [1]
    k = 0
    while max(layer) <= 81**k:
        k += 1
        next_layer = [0]*(len(layer)+15)
        for j, count in enumerate(polynomial):
            if count:
                for i, ways in enumerate(layer):
                    next_layer[i+j] += count*ways
        layer = next_layer
    assert sum(layer) == 82**k
    best = max(layer)
    print("First power of this fixed height assignment with a layer above 3^(4k):",
          k, "dimension:", 4*k, "height:", layer.index(best))
    print("Exact cardinality:", best)
    print("Ratio exceeds 1 by", 10000*(best-81**k)//81**k, "basis points (rounded down)")
    print("Exponential base lower bound:", 82**0.25)


if __name__ == "__main__":
    main()
