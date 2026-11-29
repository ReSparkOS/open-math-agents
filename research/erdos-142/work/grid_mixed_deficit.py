"""Compute H(L) for L=3,4,5 by exhaustive exact-size layers (requires NumPy).

H is the largest t for which there are three progression-free layers of size
t with no x+z=2y across the layers. Equal sizes suffice by deleting points.
"""
import numpy as np

from grid_row_exchange import direct_free, grid_maximum, large_grids, pair_table, row_masks


def separated_triple(side, target, rows, endpoint, *, any_middle=False):
    masks = np.array([sum(r << (i*side) for i, r in enumerate(grid))
                      for grid, size in large_grids(side, rows, endpoint, lambda: target)
                      if size == target], dtype=np.uint32)
    area = side*side
    for pos, mask in enumerate(masks):
        left = int(mask)
        right_candidates = masks[pos:]  # End layers may be exchanged.
        # Fix a site in the third layer. Mask every position in the second
        # layer that would complete a triple with this site and the first layer.
        available = np.zeros(len(right_candidates), dtype=np.uint8)
        allowed_masks = np.zeros(len(right_candidates), dtype=np.uint32)
        for y in range(area):
            i, j = divmod(y, side)
            reflected = 0
            for x in range(area):
                if left >> x & 1:
                    a, b = divmod(x, side)
                    c, d = 2*i-a, 2*j-b
                    if 0 <= c < side and 0 <= d < side:
                        reflected |= 1 << (c*side+d)
                    if any_middle:
                        c, d = 2*a-i, 2*b-j
                        if 0 <= c < side and 0 <= d < side:
                            reflected |= 1 << (c*side+d)
                        if (a+i)%2 == 0 and (b+j)%2 == 0:
                            reflected |= 1 << (((a+i)//2)*side+(b+j)//2)
            clear = (right_candidates & reflected) == 0
            available += clear
            allowed_masks |= clear.astype(np.uint32) << y
        for z in np.flatnonzero(available >= target):
            possible = allowed_masks[z]
            middle = masks[(masks & possible) == masks]
            if len(middle):
                return left, int(middle[0]), int(right_candidates[z])
    return None


def check_witness(side, target, triple):
    layers = []
    for mask in triple:
        grid = tuple((mask >> (i*side)) & ((1 << side)-1) for i in range(side))
        assert direct_free(grid) and mask.bit_count() == target
        layers.append({divmod(j, side) for j in range(side*side) if mask >> j & 1})
    left, middle, right = layers
    assert all((2*i-a, 2*j-b) not in right for i,j in middle for a,b in left)


if __name__ == "__main__":
    for side in (3, 4, 5):
        rows = row_masks(side)
        endpoint, _ = pair_table(side, rows)
        optimum, _ = grid_maximum(side, rows, endpoint)
        for target in range(optimum, -1, -1):
            witness = separated_triple(side, target, rows, endpoint)
            if witness is not None:
                check_witness(side, target, witness)
                print(f"L={side} G={optimum} H={target} witness={witness}", flush=True)
                break
