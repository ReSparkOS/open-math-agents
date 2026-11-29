"""Maximize the smallest of three AP-free profiles with all middle roles forbidden."""
from grid_mixed_deficit import check_witness, separated_triple
from grid_row_exchange import grid_maximum, pair_table, row_masks


if __name__ == "__main__":
    for side in (3, 4, 5):
        rows = row_masks(side)
        endpoint, _ = pair_table(side, rows)
        maximum, _ = grid_maximum(side, rows, endpoint)
        # Distribute the missing labels as evenly as possible on a maximum grid.
        lower = 2*maximum//3
        for size in range(maximum, lower-1, -1):
            witness = separated_triple(side, size, rows, endpoint, any_middle=True)
            if witness is None:
                continue
            x, y, z = witness
            for rotation in ((x,y,z), (y,z,x), (z,x,y)):
                check_witness(side, size, rotation)
            print(f"L={side} G={maximum} all-role maximum={size} witness={witness}", flush=True)
            break
        else:
            raise AssertionError("The equal-deletion construction must give a witness")
