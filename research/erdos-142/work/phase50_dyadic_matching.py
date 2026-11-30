"""Exact dual for four dyadic spacings. Run with Python 3, standard library only."""

from collections import Counter


HORIZON = 24
SPACINGS = (1, 2, 4, 8)
WEIGHTS = (1, 2, 2, 1)
NUMERATOR = 15
DENOMINATOR = 8


def transition(mask, gap):
    """Append one new largest site. Bit i designates a site i steps behind it."""
    shifted = (mask << gap) & ((1 << (HORIZON + 1)) - 1)
    for step in range(1, HORIZON // 2 + 1):
        if shifted & (1 << step) and shifted & (1 << (2 * step)):
            return None
    gain = sum(weight for step, weight in zip(SPACINGS, WEIGHTS)
               if shifted & (1 << step))
    next_mask = (shifted & ((1 << HORIZON) - 1)) | 1
    return next_mask, gain


def state_graph():
    masks = [1]
    ids = {1: 0}
    edges = []
    for mask in masks:
        outgoing = {}
        for gap in range(1, HORIZON + 2):
            result = transition(mask, gap)
            if result is None:
                continue
            next_mask, gain = result
            if next_mask not in ids:
                ids[next_mask] = len(masks)
                masks.append(next_mask)
            target = ids[next_mask]
            outgoing[target] = max(gain, outgoing.get(target, -1))
        edges.append(tuple(outgoing.items()))
    return masks, edges


def make_potential(edges):
    values = [0] * len(edges)
    for round_number in range(1, 19):
        updated = values.copy()
        for source, outgoing in enumerate(edges):
            offset = values[source] - NUMERATOR
            for target, gain in outgoing:
                candidate = offset + DENOMINATOR * gain
                if candidate > updated[target]:
                    updated[target] = candidate
        if values == updated:
            return values, round_number - 1
        values = updated
    raise AssertionError("Potential did not stabilize in the certified range")


def is_cap(sites):
    return all(2 * middle - left not in sites
               for left in sites for middle in sites if left < middle)


def counts(sites):
    return tuple(sum(x + step in sites for x in sites) for step in SPACINGS)


def main():
    masks, edges = state_graph()
    potential, rounds = make_potential(edges)
    # Check every raw allowed transition again, independently of edge merging.
    by_mask = dict(zip(masks, potential))
    raw_edges = 0
    for mask in masks:
        for gap in range(1, HORIZON + 2):
            result = transition(mask, gap)
            if result is not None:
                next_mask, gain = result
                assert by_mask[next_mask] - by_mask[mask] >= DENOMINATOR * gain - NUMERATOR
                raw_edges += 1
    assert (len(masks), sum(map(len, edges)), rounds, max(potential)) == (30352, 582566, 17, 19)

    tile = {0, 2, 6, 8, 9, 11, 15, 17}
    assert is_cap(tile) and counts(tile) == (1, 4, 2, 2)
    assert sum(w * c for w, c in zip(WEIGHTS, counts(tile))) * DENOMINATOR == NUMERATOR * len(tile)
    high = {0, 1, 3, 4}
    product = {43 * x + y for x in high for y in tile}
    assert is_cap(high) and is_cap(product)
    assert counts(product) == tuple(len(high) * c for c in counts(tile))
    print(f"{len(masks)} states, {sum(map(len, edges))} merged edges, {raw_edges} raw edges")
    print(f"{rounds} updating rounds; potential histogram {dict(sorted(Counter(potential).items()))}")
    print(f"all dual inequalities pass; tile of size {len(tile)} has overlaps {counts(tile)}")
    print(f"32-point product cap has overlaps {counts(product)}")


if __name__ == "__main__":
    main()
