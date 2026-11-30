"""Exact small checks of complementary-block grids in ternary affine phase cells."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def digits(n, width):
    return tuple(n // (3**i) % 3 for i in range(width))


def rank(cols, r):
    basis = {}
    for col in cols:
        v = list(col)
        for i in range(r):
            if v[i] == 0:
                continue
            if i not in basis:
                basis[i] = [(entry * v[i]) % 3 for entry in v]
                break
            v = [(a - v[i] * b) % 3 for a, b in zip(v, basis[i])]
    return len(basis)


def layout(cols, k):
    r = len(cols[0])
    pivots = []
    for i in reversed(range(len(cols))):
        if rank([cols[t] for t in pivots + [i]], r) > len(pivots):
            pivots.append(i)
    assert len(pivots) == r
    free = []
    groups = defaultdict(list)
    for i in range(0, len(cols) - k + 1, k):
        if any(i <= t < i + k for t in pivots):
            continue
        word = tuple(v for col in cols[i:i+k] for v in col)
        if not any(word):
            free.append(i)
            continue
        negative = tuple(-v % 3 for v in word)
        groups[min(word, negative)].append((i, word))
    pairs = []
    for group in groups.values():
        for (i, u), (j, v) in zip(group[::2], group[1::2]):
            pairs.append((i, j, u == v))
    return free, pairs


def phase(n, cols):
    x = digits(n, len(cols))
    return tuple(sum(a * v[j] for a, v in zip(x, cols)) % 3
                 for j in range(len(cols[0])))


def atom(n, q, free, pairs):
    base, steps = n, []
    for i in free:
        step = 3**i
        base -= (n // step % q) * step
        steps.append(step)
    for i, j, opposite_digits in pairs:
        u, v = n // 3**i % q, n // 3**j % q
        if v == (q-1-u if opposite_digits else u):
            step = 3**i + (-1 if opposite_digits else 1) * 3**j
            base -= u * step
            steps.append(step)
    return base, tuple(steps)


def referee(cols, k):
    d, r = len(cols), len(cols[0])
    q = 3**k
    free, pairs = layout(cols, k)
    cells = defaultdict(Counter)
    for n in range(3**d):
        cells[phase(n, cols)][atom(n, q, free, pairs)] += 1
    assert len(cells) == 3**r
    total_atoms = 0
    for z, atoms in cells.items():
        law = Counter()
        visited = set()
        for (n, steps), size in atoms.items():
            assert size == q**len(steps)
            law[len(steps)] += size
            for t in product(range(q), repeat=len(steps)):
                x = n + sum(a*b for a, b in zip(steps, t))
                assert 0 <= x < 3**d and phase(x, cols) == z and x not in visited
                assert atom(x, q, free, pairs) == (n, steps)
                visited.add(x)
        assert len(visited) == 3**(d-r)
        for j in range(len(pairs)+1):
            want = Fraction(comb(len(pairs), j) * (q-1)**(len(pairs)-j), q**len(pairs))
            assert Fraction(law[len(free)+j], len(visited)) == want
        total_atoms += len(atoms)
    print(f"d={d} r={r} k={k} Q={q}: {3**d} sites in {len(cells)} cells; "
          f"{len(free)} free blocks, {len(pairs)} pairs, {total_atoms} disjoint proper grids")


def maximal_profile_word(k):
    """Search a primitive ternary recurrence, then check all sliding windows."""
    period = 3**k-1
    start = tuple([1] + [0]*(k-1))
    for coeff in product(range(3), repeat=k):
        if coeff[0] == 0:
            continue
        state, visited, word = start, set(), list(start)
        while state not in visited:
            visited.add(state)
            last = sum(a*b for a, b in zip(coeff, state)) % 3
            word.append(last)
            state = state[1:] + (last,)
        if state != start or len(visited) != period:
            continue
        d = period//2 + k-1
        windows = [tuple(word[i:i+k]) for i in range(d-k+1)]
        classes = {min(w, tuple(-a % 3 for a in w)) for w in windows}
        assert all(any(w) for w in windows)
        assert len(classes) == len(windows) == period//2
        print(f"k={k}: {d} digit columns, all {len(classes)} nonzero profiles up to sign, "
              f"no eligible pair at any starting positions; recurrence {coeff}")
        return
    raise AssertionError("No maximal period recurrence found")


if __name__ == "__main__":
    referee([(1,0), (2,0), (0,1), (0,1), (1,1), (2,2), (0,0), (1,0), (0,1)], 1)
    referee([(v,) for v in (1,1,2,2,2,1,2,1,1)], 2)
    referee([()] * 6, 2)
    print("Every grid reconstructed in integer arithmetic; exact binomial laws verified in every cell.")
    for k in range(2, 7):
        maximal_profile_word(k)
