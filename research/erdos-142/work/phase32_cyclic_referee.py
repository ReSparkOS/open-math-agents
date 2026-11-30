"""Exhaust cyclic graph colorings through differences of adjacent blocks (Python 3).

Usage: python work/phase32_cyclic_referee.py
An input progression here is proper if its three input positions are distinct.
"""
from itertools import accumulate


def interval_extension(word, p):
    """Append a letter avoiding every new pair of equal-sum adjacent blocks."""
    start = len(word) + 1
    forbidden = set()
    for width in range(1, start // 2 + 1):
        lower = sum(word[start - 2 * width:start - width])
        upper = sum(word[start - width:])
        forbidden.add((lower - upper) % p)
    return [word + (a,) for a in range(p) if a not in forbidden]


def cycle_completions(word, p, forbid_period_two=False):
    """Complete the normalized difference list around the cycle, then integrate."""
    q = len(word) + 1
    # A newly tested pair of consecutive blocks must contain the missing letter.
    # Its coefficient is either +1 or -1. All unaffected pairs were tested already.
    correction = set()
    doubled = word + (0,) + word
    partial = list(accumulate(doubled, initial=0))
    max_width = q // 2 if forbid_period_two else (q - 1) // 2
    for d in range(1, max_width + 1):
        for j in range(q - 2*d, q):
            imbalance = partial[j + 2*d] - 2*partial[j+d] + partial[j]
            coefficient = 1 if j + d <= q - 1 else -1
            correction.add((-imbalance*coefficient) % p)
        if len(correction) == p:
            return
    for letter in range(p):
        if letter in correction:
            continue
        total = sum(word) + letter
        for slope in range(p):
            if (total + q*slope) % p:
                continue
            yield tuple(v % p for v in accumulate(
                (a+slope for a in word), initial=0))


def direct(f, p, strong=False):
    q = len(f)
    return all((f[(j-d) % q] + f[(j+d) % q] - 2*f[j]) % p
               for j in range(q)
               for d in range(1, (q//2 if strong else (q-1)//2) + 1))


def characteristic17():
    graph = [0]*17
    for k in range(16):
        graph[pow(3, k, 17)] = pow(3, k, 5)
    return tuple(graph)


def normalized_word(f, p):
    g = [(b-a) % p for a,b in zip(f, f[1:])]
    scale = pow(g[1]-g[0], -1, p)
    return tuple((v-g[0])*scale % p for v in g)


def main(p):
    # For length >=3, the first two differences must differ. A constant shift
    # and multiplication by a nonzero scalar normalize them to 0 and 1.
    words = {(0,1)}
    possible = [1,2]
    strong = [1,2]
    q = 3
    exceptional = characteristic17()
    while words:
        solutions = {f for w in words for f in cycle_completions(w, p)}
        if solutions:
            assert all(direct(f, p) for f in solutions)
            possible.append(q)
        # The only extra row in the inclusive convention has coincident endpoints.
        # For odd p its obstruction is simply equality across a half turn.
        strong_set = {f for f in solutions if q%2 or
                      all(f[j] != f[j+q//2] for j in range(q//2))}
        if strong_set:
            assert all(direct(f, p, strong=True) for f in strong_set)
            strong.append(q)
        print(f"p={p} q={q} ordinary={len(words)} cycles={len(solutions)} "
              f"cycles_with_no_nonconstant_row={len(strong_set)}")
        if p==5 and q==17:
            def normalize(f):
                k = pow(f[0]+f[2]-2*f[1], -1, 5)
                return tuple((v-f[0])*k % 5 for v in f)
            translates = {normalize(exceptional[j:]+exceptional[:j]) for j in range(17)}
            assert solutions == translates
            assert {tuple(sorted(f.count(i) for i in range(5)))
                    for f in solutions} == {(1,4,4,4,4)}
            print("All cyclic F17->F5 maps are translates of the quartic "
                  "character up to affine output normalization.")
        if p==5 and 28<=q<=34:
            expected = {normalized_word([exceptional[(j+i)%17] for i in range(q)], 5)
                        for j in range(17)}
            assert words == expected
        words = {v for w in words for v in interval_extension(w,p)}
        q += 1
    print("last interval length", q-1)
    print("all proper cyclic lengths", possible)
    print("all cyclic lengths under no nonconstant row", strong)
    assert possible == {3:[1,2,3,4,6,8],5:[1,2,3,4,5,6,7,8,10,12,14,16,17,20,24,34]}[p]
    return q - 1


if __name__ == "__main__":
    print("quartic character on F17:", characteristic17())
    assert direct(characteristic17(), 5)
    assert [main(p) for p in (3,5)] == [8,34]
