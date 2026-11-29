"""Test mixed triples of *all* maximizing square profiles through side 7.

For ordered layers X,Y,Z, a surviving middle site y needs x+z=2y.
X and Z are interchangeable. Each bit represents one point of a square.
"""
from itertools import combinations_with_replacement

from grid_row_exchange import grid_maximum, large_grids, pair_table, row_masks


def triple_test(side):
    rows = row_masks(side)
    endpoint, _ = pair_table(side, rows)
    optimum, _ = grid_maximum(side, rows, endpoint)
    masks = [sum(row << (i*side) for i, row in enumerate(grid))
             for grid, _ in large_grids(side, rows, endpoint, lambda: optimum)]
    area = side*side
    points = {mask: [divmod(i, side) for i in range(area) if mask >> i & 1]
              for mask in masks}
    min_common = min_middle = optimum
    witness = None
    for left, right in combinations_with_replacement(masks, 2):
        centers = 0
        for i, j in points[left]:
            for k, l in points[right]:
                if (i+k) % 2 == 0 and (j+l) % 2 == 0:
                    centers |= 1 << (((i+k)//2)*side + (j+l)//2)
        shared = left & right
        min_common = min(min_common, min((shared & mask).bit_count() for mask in masks))
        score, middle = min(((centers & mask).bit_count(), mask) for mask in masks)
        if score < min_middle or witness is None:
            min_middle, witness = score, (left, middle, right)
    # Independently validate the attaining triple by reflecting around each middle site.
    left, middle, right = witness
    right_points = set(points[right])
    direct = sum(any((2*i-a, 2*j-b) in right_points for a,b in points[left])
                 for i,j in points[middle])
    assert direct == min_middle
    print(side, optimum, len(masks), min_common, min_middle, witness, flush=True)
    return min_middle


if __name__ == "__main__":
    print("side / maximum / profiles / min shared / min possible midpoints / attaining masks")
    for side in range(3, 8):
        triple_test(side)
