"""Verify a matching 29-site lower witness on the order-75 section."""
from itertools import product


def main():
    masks = (10898435, 20045843, 14202892)
    sites = {(i // 5, i % 5, k) for k, mask in enumerate(masks)
             for i in range(25) if (mask >> i) & 1}
    assert len(sites) == 29
    moduli = (5, 5, 3)
    rows = {y: [] for y in sites}
    for y, x in product(sites, repeat=2):
        z = tuple((2 * a - b) % m for a, b, m in zip(y, x, moduli))
        if z in sites and x != z:
            rows[y].append((x, z))
    active = set(sites)
    layers = []
    while active:
        exposed = {y for y in active if all(x not in active or z not in active
                                             for x, z in rows[y])}
        assert exposed
        layers.append(exposed)
        active -= exposed
    h = {p: 3 ** (len(layers) - 1 - i) for i, layer in enumerate(layers) for p in layer}
    assert all(h[x] + h[z] > 2 * h[y] for y in rows for x, z in rows[y])
    print("Verified 29 points in the 75-site section.", len(layers), "height layers.")


if __name__ == "__main__":
    main()
