"""Exact small-grid test for a scale comparison for three-term progressions.

Rows are bitmasks on {0,...,m-1}. A row is admissible when it has no
nonconstant three-term progression. For equally spaced *distinct* rows,
the column triple must also be equally spaced, including vertical triples.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def row_masks(m):
    return sorted(
        (mask for mask in range(1 << m)
         if not any(mask & (mask >> h) & (mask >> (2*h))
                    for h in range(1, (m+1)//2))),
        key=int.bit_count, reverse=True,
    )


def pair_table(m, rows):
    endpoint = {}
    middle = {}
    for left, right in product(rows, repeat=2):
        end = mid = 0
        for x in range(m):
            for y in range(m):
                if not (left >> x & 1 and right >> y & 1):
                    continue
                if 0 <= 2*y-x < m:
                    end |= 1 << (2*y-x)
                if (x+y) % 2 == 0:
                    mid |= 1 << ((x+y)//2)
        endpoint[left, right] = end
        middle[left, right] = mid
    return endpoint, middle


def large_grids(m, rows, endpoint, threshold):
    """Enumerate grids reaching a threshold, which may increase during search."""
    r = rows[0].bit_count()

    def search(prefix, score):
        k = len(prefix)
        if k == m:
            yield tuple(prefix), score
            return
        blocked = 0
        for h in range(1, k//2+1):
            blocked |= endpoint[prefix[k-2*h], prefix[k-h]]
        for row in rows:
            value = score + row.bit_count()
            if value + (m-k-1)*r < threshold():
                break
            if not row & blocked:
                prefix.append(row)
                yield from search(prefix, value)
                prefix.pop()

    yield from search([], 0)


def grid_maximum(m, rows, endpoint):
    max_size = 0
    best = ()
    for grid, score in large_grids(m, rows, endpoint, lambda: max_size + 1):
        best, max_size = grid, score
    return max_size, best


def forbidden(index, grid, endpoint, middle):
    m = len(grid)
    mask = 0
    for h in range(1, m):
        if index-2*h >= 0:
            mask |= endpoint[grid[index-2*h], grid[index-h]]
        if index+2*h < m:
            mask |= endpoint[grid[index+2*h], grid[index+h]]
        if index-h >= 0 and index+h < m:
            mask |= middle[grid[index-h], grid[index+h]]
    return mask


def line_stable(grid, rows, endpoint, middle):
    for j, row in enumerate(grid):
        blocked = forbidden(j, grid, endpoint, middle)
        if row & blocked:
            return False
        if any(r.bit_count() > row.bit_count() and not r & blocked for r in rows):
            return False
    return True


def transpose(grid):
    return tuple(sum(((r >> j) & 1) << i for i, r in enumerate(grid))
                 for j in range(len(grid)))


def direct_free(grid):
    points = {(i, j) for i, row in enumerate(grid) for j in range(len(grid)) if row >> j & 1}
    return all((2*u-x, 2*v-y) not in points for x,y in points for u,v in points
               if (x,y) != (u,v))


def anchor_bound(grid, chosen, rows, endpoint, middle):
    """Upper bound for completions that agree with grid on the chosen rows."""
    frozen = tuple(row if j in chosen else 0 for j, row in enumerate(grid))
    bound = sum(row.bit_count() for row in frozen)
    for j in range(len(grid)):
        if j not in chosen:
            blocked = forbidden(j, frozen, endpoint, middle)
            bound += next(row.bit_count() for row in rows if not row & blocked)
    return bound


def best_fixed_row_bound(m, rows, endpoint, middle):
    """Choose half of the row indices before learning any of their contents."""
    capacity = [next(row.bit_count() for row in rows if not row & blocked)
                for blocked in range(1 << m)]
    best = m * rows[0].bit_count()
    for chosen in combinations(range(m), m//2):
        if chosen > tuple(sorted(m-1-j for j in chosen)):
            continue  # Reflection exchanges these choices of rows.
        remaining = [j for j in range(m) if j not in chosen]
        worst = 0
        for masks in product(rows, repeat=len(chosen)):
            grid = [0] * m
            for j, row in zip(chosen, masks):
                grid[j] = row
            if any(grid[j] & forbidden(j, grid, endpoint, middle) for j in chosen):
                continue
            bound = sum(row.bit_count() for row in masks)
            bound += sum(capacity[forbidden(j, grid, endpoint, middle)] for j in remaining)
            worst = max(worst, bound)
            if worst >= best:
                break
        best = min(best, worst)
    return best


def adaptive_counts(m, rows, endpoint, middle, minimum):
    choices = list(combinations(range(m), m//2))

    @lru_cache(maxsize=None)
    def completion_bound(chosen, values):
        frozen = [0] * m
        for j, value in zip(chosen, values):
            frozen[j] = value
        return anchor_bound(frozen, chosen, rows, endpoint, middle)

    counts = Counter()
    for grid, size in large_grids(m, rows, endpoint, lambda: minimum):
        bound = min(completion_bound(chosen, tuple(grid[j] for j in chosen))
                    for chosen in choices)
        counts[size, bound] += 1
    return counts


if __name__ == "__main__":
    for m in range(3, 8):
        rows = row_masks(m)
        endpoint, middle = pair_table(m, rows)
        best, grid = grid_maximum(m, rows, endpoint)
        assert direct_free(grid)
        assert line_stable(grid, rows, endpoint, middle)
        assert line_stable(transpose(grid), rows, endpoint, middle)
        if m <= 3:
            assert best == max(sum(r.bit_count() for r in candidate)
                               for candidate in product(rows, repeat=m) if direct_free(candidate))
        print(f"m={m}, 1D maximum={rows[0].bit_count()}, grid maximum={best}, rows={grid}")
        bounds = [(anchor_bound(grid, chosen, rows, endpoint, middle), chosen)
                  for chosen in combinations(range(m), m//2)]
        bound, chosen = min(bounds)
        assert bound >= best
        print(f"  freezing rows {chosen} gives completion bound {bound}")
        if m <= 6:
            uniform_bound = best_fixed_row_bound(m, rows, endpoint, middle)
            assert uniform_bound >= best
            print(f"  best bound with half the indices fixed in advance: {uniform_bound}")
        if m == 6:
            counts = adaptive_counts(m, rows, endpoint, middle, best-1)
            print(f"  counts by (grid size, adaptive completion bound): {sorted(counts.items())}")
        if m == 4:
            fixed = (3, 11, 8, 6)
            assert direct_free(fixed)
            size = sum(r.bit_count() for r in fixed)
            improvements = [candidate for candidate in product(rows, repeat=m)
                            if sum(r.bit_count() for r in candidate) > size and direct_free(candidate)]
            for axis, masks in (("rows", fixed), ("columns", transpose(fixed))):
                changes, witness = min((sum(a != b for a, b in zip(masks, other)), other)
                                       for other in improvements)
                assert changes == 3
                print(f"  improving the {size}-point example {fixed} takes {changes} {axis}: {witness}")
