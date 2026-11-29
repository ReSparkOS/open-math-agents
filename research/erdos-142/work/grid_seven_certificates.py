"""Audit exact three- and four-line completion bounds on all largest 7x7 grids."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from grid_row_exchange import (
    anchor_bound, direct_free, grid_maximum, large_grids, pair_table,
    row_masks, transpose,
)


def audit():
    side = 7
    rows = row_masks(side)
    endpoint, middle = pair_table(side, rows)
    optimum, _ = grid_maximum(side, rows, endpoint)
    choices = {n: list(combinations(range(side), n)) for n in (3, 4)}

    @lru_cache(maxsize=None)
    def upper(indices, masks):
        frozen = [0] * side
        for index, mask in zip(indices, masks):
            frozen[index] = mask
        return anchor_bound(frozen, indices, rows, endpoint, middle)

    def best_bound(grid, count):
        return min(upper(indices, tuple(grid[j] for j in indices))
                   for indices in choices[count])

    counts = Counter()
    witness = None
    for grid, size in large_grids(side, rows, endpoint, lambda: optimum):
        assert size == optimum and direct_free(grid)
        row_bound = best_bound(grid, 3)
        column_bound = best_bound(transpose(grid), 3)
        counts[row_bound, column_bound, best_bound(grid, 4)] += 1
        if min(row_bound, column_bound) > optimum:
            witness = grid
    print("Maximum:", optimum)
    print("Counts by (best 3 rows, best 3 columns, best 4 rows):")
    for bounds, count in sorted(counts.items()):
        print(bounds, count)
    print("Example defeating both directions:", witness)


if __name__ == "__main__":
    audit()
