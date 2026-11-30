"""Exact checks for repeated integer rectangles and reflected holes."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def is_cap(points):
    return all(2 * y - x not in points for x in points for y in points if x != y)


def rectangle_audit(cap, centers, rights, shift):
    assert is_cap(cap) and not centers & rights and (centers | rights) <= cap
    n = len(cap)
    neighbors = {
        c: {r for r in rights if 2 * c - r + shift in cap} for c in centers
    }
    edges = sum(map(len, neighbors.values()))
    fibers = defaultdict(list)
    homomorphisms = 0
    for c, d in product(centers, repeat=2):
        common = neighbors[c] & neighbors[d]
        homomorphisms += len(common) ** 2
        if c == d:
            continue
        for r, s in permutations(common, 2):
            labels = tuple(2 * mid - end + shift for mid in (c, d) for end in (r, s))
            assert len(set(labels)) == 4 and labels[0] + labels[3] == labels[1] + labels[2]
            fibers[labels].append((c, d, r, s))

    proper = sum(map(len, fibers.values()))
    largest = max(map(len, fibers.values()), default=0)
    assert homomorphisms * n**4 >= edges**4
    assert homomorphisms - proper <= 2 * n**3
    assert (largest + 2) * n**7 >= edges**4
    assert homomorphisms * len(centers)**2 * len(rights)**2 >= edges**4
    assert homomorphisms - proper <= (len(centers) + len(rights)) * edges
    assert largest * n**7 + edges * n**5 >= 16 * edges**4
    for labels, realizations in fibers.items():
        c, d, r, s = realizations[0]
        shifts = {other[0] - c for other in realizations}
        assert {(c+u, d+u, r+2*u, s+2*u) for u in shifts} == set(realizations)
        changes = {2 * (u - v) for u in shifts for v in shifts}
        assert all(label - shift + change not in cap for label in labels for change in changes)
    return edges, proper, largest


def tag_construction(source):
    span = max(source) - min(source) + 1
    counts = Counter(x + z - 2*y for x, y, z in product(source, repeat=3))
    shift, best = max(counts.items(), key=lambda pair: pair[1])
    left = {32*x for x in source}
    middle = {32*y + 4 for y in source}
    right = {32*(z-shift) + 9 for z in source}
    cap = left | middle | right
    assert len(cap) == 3 * len(source)
    assert max(cap) - min(cap) + 1 <= 96*(span-1) + 10
    assert best*(4*span-3) >= len(source)**3
    assert {2*c-r+1 for c in middle for r in right} & cap <= left
    assert all(v % 32 not in (8, 31) for v in cap)
    edges, proper, largest = rectangle_audit(cap, middle, right, 1)
    assert edges == best
    all_units = {(a, c, 2*c-a+1) for a in cap for c in cap if 2*c-a+1 in cap}
    assert len(all_units) == 2 * best
    assert all(c in middle and ((a in left and r in right) or (r in left and a in right))
               for a, c, r in all_units)
    return edges, proper, largest


def planted():
    # This input has multiple placements for one fixed matrix of four anchors.
    shifts = {0, 1, 3, 4}
    left = {32*(2*c-r) for c in (0, 20) for r in (0, 111)}
    middle = {32*(c+u)+4 for c in (0, 20) for u in shifts}
    right = {32*(r+2*u)+9 for r in (0, 111) for u in shifts}
    result = rectangle_audit(left | middle | right, middle, right, 1)
    assert result[2] >= len(shifts)
    return result


def main():
    total = 0
    rows = 0
    for size in range(1, 9):
        for subset in combinations(range(8), size):
            source = set(subset)
            if is_cap(source):
                edges, _, _ = tag_construction(source)
                rows += edges
                total += 1
    print(f"All {total} nonempty caps in [0,8) tested; {rows} designated edges in total.")
    print("Planted input (edges, ordered proper rectangles, largest translation family):", planted())
    print("All reflected holes, role exclusions and integer counting inequalities passed.")


if __name__ == "__main__":
    main()
