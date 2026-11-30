"""Exact primal/dual verification for integers with two forbidden 3AP spacings."""
from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def candidate(x, y):
    """Return predicted density and an attaining periodic occupation word."""
    d = gcd(x, y)
    a, b = x // d, y // d
    if b % 3 and a % 3:
        word = (1, 1, 0)
    else:
        if a % 3 == 0:
            a, b = b, a
        s = 3 - a % 3
        m = a + s*b
        short = (1, 1, 0)*(m//3) + ((0,) if s == 2 else (1, 0))
        inv = pow(b, -1, m)
        word = tuple(short[i*inv % m] for i in range(m))
    lifted = tuple(value for value in word for _ in range(d))
    return Fraction(sum(word), len(word)), lifted


def accepts(word, x, y):
    m = len(word)
    return all(not (word[i] and word[(i+t) % m] and word[(i+2*t) % m])
               for i in range(m) for t in (x, y))


def transfer_upper(x, y, density):
    """Bellman inequalities: certify every directed cycle has transformed weight <=0."""
    memory = 2*max(x, y)
    low = (1 << memory) - 1
    states = [w for w in range(low+1)
              if all(not (w & (w >> t) & (w >> (2*t))) for t in (x, y))]
    edges = {}
    for w in states:
        edges[w] = [((w << 1 | bit) & low, bit) for bit in (0, 1)
                    if not bit or all(not (((w >> (t-1)) & (w >> (2*t-1))) & 1)
                                      for t in (x, y))]
    potentials = dict.fromkeys(states, 0)
    pending = deque(states)
    waiting = set(states)
    while pending:
        w = pending.popleft()
        waiting.remove(w)
        for z, bit in edges[w]:
            score = potentials[w]+bit*density.denominator-density.numerator
            if score > potentials[z]:
                potentials[z] = score
                if score > len(states)*density.denominator:
                    raise AssertionError("positive cycle")
                if z not in waiting:
                    pending.append(z)
                    waiting.add(z)
    for w in states:
        for z, bit in edges[w]:
            assert potentials[z] >= potentials[w]+bit*density.denominator-density.numerator
    return len(states), sum(map(len, edges.values()))


def block_lemma(a):
    """Check the short binary certificate by itself, including the case a=1."""
    s = 3-a % 3
    count = 0
    for holes in product((0, 1), repeat=a+s):
        if any(sum(holes[i:i+3]) == 0 for i in range(len(holes)-2)):
            continue
        rises = sum(holes[i] < holes[a+i] for i in range(s))
        assert sum(holes[:a])+rises >= (a+2)//3
        count += 1
    return count


if __name__ == "__main__":
    local = sum(block_lemma(a) for a in range(1, 16) if a % 3)
    print("Binary block inequalities checked:", local)
    total_states = total_edges = 0
    for x, y in combinations(range(1, 8), 2):
        val, word = candidate(x, y)
        assert accepts(word, x, y)
        states, edges = transfer_upper(x, y, val)
        total_states += states
        total_edges += edges
        print(f"steps {x},{y}: {val}; dual states {states}, edges {edges}")
    print("Bellman certificates across 21 spacings:", total_states, "states,", total_edges, "edges")
    pairs = 0
    for x, y in combinations(range(1, 101), 2):
        val, word = candidate(x, y)
        assert accepts(word, x, y) and Fraction(sum(word), len(word)) == val
        pairs += 1
    print("Periodic lower witnesses checked:", pairs)
    longer_words = longer_periods = 0
    for q in range(2, 9):
        for a in range(1, 12):
            if gcd(a, q) != 1:
                continue
            s = q-a%q
            for holes in product((0, 1), repeat=a+s):
                if any(not any(holes[i:i+q]) for i in range(a+s-q+1)):
                    continue
                assert sum(holes[:a])+sum(holes[i] < holes[a+i] for i in range(s)) >= (a+q-1)//q
                longer_words += 1
            for k in range(1, 5):
                b = q*k
                if gcd(a, b) != 1:
                    continue
                m = a+s*b
                K = (m+q-1)//q
                h = {(q*i) % m for i in range(K)}
                assert len(h) == K
                assert all(any((i+t*d) % m in h for t in range(q))
                           for i in range(m) for d in (1, s))
                longer_periods += 1
    print("Lengths 2 through 8:", longer_words, "local words,", longer_periods, "periodic witnesses")
