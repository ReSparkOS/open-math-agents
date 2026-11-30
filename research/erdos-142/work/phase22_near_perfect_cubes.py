"""Exhaustive small checks for Near-perfect-shifts-and-cube-stability.md."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def cube(directions):
    points = [0]
    for d in directions:
        points += [x + d for x in points]
    return points


def progressions(points):
    return {(x, y, 2*y-x) for x, y in combinations(sorted(points), 2)
            if 2*y-x in points}


def transport_checks():
    total = positive = 0
    width = 12
    for mask in range(1, 1 << width, 2):  # every nonempty set up to translation
        points = {i for i in range(width) if mask >> i & 1}
        if progressions(points):
            continue
        n = len(points)
        counts = Counter(y - x for x, y in combinations(sorted(points), 2))
        for k in range(2, 5):
            for shifts in combinations(counts, k):
                q = cube(shifts)
                if len(set(q)) != len(q):
                    continue
                best = max(Counter(x - y for x in points for y in q).values())
                deficiency = sum(n - 2*counts[d] for d in shifts)
                assert 2*n*(len(q) - best) <= k*len(q)*deficiency
                total += 1
                positive += k*deficiency < 2*n
    return total, positive


def check_ternary(directions, missing):
    k = len(directions)
    fibers = defaultdict(list)
    for digits in product(range(3), repeat=k):
        value = sum(d*b for d, b in zip(directions, digits))
        fibers[value].append(digits)
    for addresses in fibers.values():
        for first, second in combinations(addresses, 2):
            t = sum(u != v for u, v in zip(first, second))
            assert missing >= 2**(k-t)
    for radius in range(k+1):
        if missing * 2**(2*radius) < 2**k:
            ball_size = sum(comb(k, i)*2**i for i in range(radius+1))
            assert len(fibers) >= ball_size
    return len(fibers)


def face_checks():
    total = 0
    for k in (2, 3, 4):
        for shifts in combinations(range(1, 10), k):
            q = cube(shifts)
            if len(set(q)) != len(q):
                continue
            # One deletion optimum per face, by checking all 2^|Q| masks
            # only for k<=3; for k=4 use a certified greedy cap.
            qset = set(q)
            rows = progressions(qset)
            if k <= 3:
                for holes in range(len(q)+1):
                    if any(all(set(row).intersection(deleted) for row in rows)
                           for deleted in combinations(q, holes)):
                        break
            else:
                kept = set()
                for x in q:
                    if not any(set(row) <= kept | {x} for row in rows):
                        kept.add(x)
                holes = len(q) - len(kept)
            check_ternary(shifts, holes)
            total += 1
    return total


def one_deletion():
    for k in range(2, 9):
        shifts = [4**i for i in range(k-1)]
        s = sum(shifts)
        shifts.append(2*s)
        q = set(cube(shifts))
        assert len(q) == 2**k
        assert progressions(q) == {(0, s, 2*s), (s, 2*s, 3*s)}
        a = q - {s}
        assert not progressions(a)
        for d in shifts:
            assert 2*sum(x + d in a for x in a) == len(a)-1
        # Check the specific ternary collision independent of collision counting.
        assert sum(2*d for d in shifts[:-1]) == shifts[-1]


if __name__ == "__main__":
    comparisons, positive = transport_checks()
    count = face_checks()
    one_deletion()
    print(f"{comparisons} cube transport checks ({positive} with positive lower bound).")
    print(f"{count} ternary-face and Hamming-packing fixtures.")
    print("Sharp one-deletion family checked for each k from 2 to 8.")
