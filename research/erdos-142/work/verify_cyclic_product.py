"""Check cyclic midpoint inequalities and count a largest common-height level exactly.

Usage: python verify_cyclic_product.py cyclic-budget-*.json
The paths may include unexpanded wildcard patterns.
"""
import argparse
from collections import Counter
from itertools import combinations
import glob
import json
from math import gcd


def check_block(record):
    modulus = record["modulus"]
    residues = record["residues"]
    levels = record["heights"]
    assert modulus > 1 and modulus % 2 == 1
    assert len(residues) == len(set(residues)) == len(levels) and levels
    assert all(type(x) is int and 0 <= x < modulus for x in residues)
    assert all(type(h) is int and h >= 0 for h in levels)
    assert max(levels) == record["height_cap"]
    heights = dict(zip(residues, levels))
    inv_two = pow(2, -1, modulus)
    triples = 0
    for x, z in combinations(residues, 2):
        middle = (x + z) * inv_two % modulus
        if middle in heights:
            assert heights[x] + heights[z] > 2 * heights[middle]
            triples += 1
    return Counter(levels), triples


def verify_product(records):
    modulus = product = 1
    counts = [1]
    blocks = []
    for record in sorted(records, key=lambda d: d["modulus"]):
        m = record["modulus"]
        assert gcd(modulus, m) == 1
        freq, triples = check_block(record)
        size = sum(freq.values())
        combined = [0] * (len(counts) + max(freq))
        for height, count in enumerate(counts):
            if count:
                for increment, ways in freq.items():
                    combined[height + increment] += count * ways
        modulus *= m
        product *= size
        counts = combined
        blocks.append([m, size, max(freq), triples])
    assert sum(counts) == product
    return dict(blocks=blocks, modulus=modulus, point_product=product,
                height_range=len(counts)-1, pigeonhole=(product+len(counts)-1)//len(counts),
                largest_layer=max(counts), height=counts.index(max(counts)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    paths = [f for word in parser.parse_args().files for f in glob.glob(word)]
    if not paths:
        parser.error("no certificates matched the input patterns")
    records = []
    for path in paths:
        with open(path, encoding="utf-8-sig") as f:
            records.append(json.load(f))
    print(json.dumps(verify_product(records), indent=2))
