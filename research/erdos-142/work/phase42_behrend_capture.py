"""Compare the integer addition counts with genuine sums on a digit sphere."""
from itertools import combinations
from math import log, sqrt


def integer_code(vertex, dimension):
    return sum(((vertex >> i) & 1) * 3**i for i in range(dimension))


def best_cube(n):
    dimension = (n - 1).bit_length()
    vertices = range(2**dimension)
    subsets = list(combinations(vertices, n))
    best, example = 0, None
    for left in subsets:
        for right in subsets:
            counts = [0] * len(vertices)
            for x in left:
                for y in right:
                    if x & y == 0:
                        counts[x | y] += 1
            outputs = sorted(vertices, key=counts.__getitem__, reverse=True)[:n]
            hits = sum(counts[z] for z in outputs)
            if hits > best:
                best, example = hits, (left, right, sorted(outputs))
    encoded = [tuple(integer_code(v, dimension) for v in role) for role in example]
    x_set, y_set, z_set = encoded
    assert all(a + b != 2 * c for role in encoded
               for a, b in combinations(role, 2) for c in role)
    assert best == sum(x + y in z_set for x in x_set for y in y_set)
    return best, encoded


if __name__ == "__main__":
    for n, unrestricted, spherical in [(2, 3, 3), (3, 6, 6), (4, 10, 9), (5, 13, 13)]:
        found, example = best_cube(n)
        assert found == spherical
        rates = [log(n*n / count) / log(n) for count in (unrestricted, found)]
        costs = [log(n*n / count) / sqrt(log(n)) for count in (unrestricted, found)]
        print(f"n={n} unrestricted={unrestricted} sphere={found} "
              f"power losses={rates[0]:.6f}/{rates[1]:.6f} "
              f"square-root costs={costs[0]:.6f}/{costs[1]:.6f}")
        print(f"  base-three integer example: {example}")
