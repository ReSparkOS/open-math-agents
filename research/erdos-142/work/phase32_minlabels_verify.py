"""Two independent exact checks of a five-label full graph over Z/35."""
from collections import Counter
from itertools import combinations, product

WORD = (1, 2, 2, 5, 0, 5, 0, 4, 5, 5, 1, 1, 0, 4, 0, 4, 5, 5,
        1, 1, 5, 4, 5, 0, 4, 2, 4, 0, 0, 1, 4, 1, 4, 2, 1)


def centered_differences():
    return Counter((WORD[(i-h)%35] + WORD[(i+h)%35] - 2*WORD[i]) % 11
                   for i, h in product(range(35), range(1, 35)))


def endpoint_test():
    graph = {(i, value) for i, value in enumerate(WORD)}
    collisions = []
    for (x,a), (z,c) in combinations(sorted(graph), 2):
        midpoint = (18*(x+z)%35, 6*(a+c)%11)
        if midpoint in graph:
            collisions.append((x, midpoint, z))
    return collisions


if __name__ == "__main__":
    assert len(WORD) == 35 and set(WORD) == {0, 1, 2, 4, 5}
    distribution = centered_differences()
    assert sum(distribution.values()) == 1190 and 0 not in distribution
    assert not endpoint_test()
    print("Full 35-site word:", WORD)
    print("Label multiplicities:", sorted(Counter(WORD).items()))
    print("1190 oriented nonzero-step defects modulo 11:", sorted(distribution.items()))
    print("595 distinct-endpoint pairs tested independently; occupied midpoints: 0")
