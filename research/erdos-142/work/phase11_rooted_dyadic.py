"""Direct integer referee for rooted tests on signed powers of two."""
from itertools import combinations, product


def triples(sites):
    return {(x, y, z) for x, y, z in combinations(sorted(sites), 3) if x+z == 2*y}


def run():
    for length in range(1, 65):
        sites = {0} | {sign*2**j for j in range(length) for sign in (-1, 1)}
        expected = {(-2**j, 0, 2**j) for j in range(length)}
        for j in range(length-1):
            for sign in (-1, 1):
                expected.add(tuple(sorted((0, sign*2**j, sign*2**(j+1)))))
        for j in range(length-2):
            for sign in (-1, 1):
                expected.add(tuple(sorted((sign*2**j, -sign*2**(j+1), sign*2**(j+2)))))
        assert triples(sites) == expected
        chosen = {(-1 if j % 3 else 1)*2**j for j in range(length) if j % 3 != 2}
        assert not triples(chosen | {0})
        assert len(chosen) == (2*length+2)//3
        if length <= 9:
            best = 0
            for signs in product((-1, 0, 1), repeat=length):
                test = {s*2**j for j, s in enumerate(signs) if s} | {0}
                if not any(set(row) <= test for row in expected):
                    best = max(best, len(test)-1)
            assert best == len(chosen)
    print("All integer triples matched through 64 scales; exhaustive rooted maxima matched through 9.")


if __name__ == "__main__":
    run()
