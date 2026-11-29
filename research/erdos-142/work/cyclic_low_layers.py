"""Find the largest low level among products of supplied cyclic certificates.

The enumeration fixes a modulus list and varies the choice of one certificate
per modulus. Since all heights are nonnegative, truncating polynomials leaves
all coefficients through the cutoff exact.
"""
import argparse
from pathlib import Path
import json
import math
import numpy as np
from verify_cyclic_product import check_block


def optimize(directory, moduli, cutoff, reverse=False):
    assert len(moduli) == len(set(moduli)) and cutoff >= 0
    order = 1
    for m in moduli:
        assert math.gcd(order, m) == 1
        order *= m
    choices = []
    size_bound = 1
    for m in moduli:
        group = {}
        max_size = 0
        for variant in ("budget", "heights", "room", "shift", "minimum"):
            path = directory / f"cyclic-{variant}-{m}.json"
            if not path.is_file() or not path.stat().st_size:
                continue
            record = json.loads(path.read_text(encoding="utf-8-sig"))
            assert record["modulus"] == m
            freq, _ = check_block(record)
            max_size = max(max_size, sum(freq.values()))
            if reverse:
                cap = record["height_cap"]
                freq = {cap-i:n for i,n in freq.items()}
            coefficients = tuple(freq.get(i, 0) for i in range(min(cutoff, max(freq)) + 1))
            group.setdefault(coefficients, path.name)
        if not group:
            raise ValueError(f"no certificates for modulus {m}")
        size_bound *= max_size
        choices.append([(name, np.array(key, dtype=np.int64)) for key, name in group.items()])
    assert size_bound <= np.iinfo(np.int64).max
    best_size, best_height, best_files = 0, None, []
    combinations = 0

    def visit(i, coefficients, paths):
        nonlocal best_size, best_height, best_files, combinations
        if i == len(choices):
            combinations += 1
            height = int(np.argmax(coefficients))
            size = int(coefficients[height])
            if size > best_size:
                best_size, best_height, best_files = size, height, paths
            return
        for name, other in choices[i]:
            combined = np.convolve(coefficients, other)[:cutoff+1]
            visit(i+1, combined, paths + [name])

    visit(0, np.array([1], dtype=np.int64), [])
    if reverse:
        best_height = sum(json.loads((directory / name).read_text(encoding="utf-8-sig"))["height_cap"]
                          for name in best_files) - best_height
    return dict(modulus=order, cutoff=cutoff, reverse=reverse, combinations=combinations,
                count=best_size, height=best_height, files=best_files)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", type=int, nargs="+")
    parser.add_argument("--cutoff", type=int, default=1024)
    parser.add_argument("--reverse", action="store_true")
    args = parser.parse_args()
    result = optimize(Path(__file__).parent, args.moduli, args.cutoff, args.reverse)
    print(json.dumps(result, indent=2))
