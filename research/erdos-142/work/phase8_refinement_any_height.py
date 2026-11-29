"""Area certificate for arbitrary heights inside Claude's 178-cell footprint.

Pass the 0078 JSON as a filename or '-' for stdin. The 48 translated cyclic
diagonals have the same allowable indices at every interior fine-grid phase.
Each highest tie class must have no distinct reflected pair in the restricted
set. This checker exhausts every deletion of at most four sites on each line.
"""
import argparse
import json
import sys
from itertools import combinations
from pathlib import Path


def peelable(points):
    while points:
        bases = {i % 24 for i in points}
        blocked = {y for y in bases if any((2*y-i) % 48 in points
                                           for i in points if i % 24 != y)}
        if blocked == bases:
            return False
        points = {i for i in points if i % 24 in blocked}
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mask')
    args = parser.parse_args()
    assert __debug__, 'Run with assertions enabled.'
    data = json.loads(sys.stdin.read() if args.mask == '-' else Path(args.mask).read_text())
    cells = {tuple(p) for p in data['points']}
    assert data['q'] == 24 and len(cells) == 178
    loss = []
    total = 0
    for c in range(48):
        points = {i for i in range(48) if (i // 2, ((c-i) % 48) // 2) in cells}
        total += len(points)
        minimum = 5
        for n in range(5):
            if any(peelable(points.difference(drop)) for drop in combinations(sorted(points), n)):
                minimum = n
                break
        loss.append(minimum)
    assert total == 712 and sum(loss) == 51
    assert total - sum(loss) == 661 < 48**2 * 7 // 24
    print('Lower bounds on deletions by diagonal:', *loss)
    print('712 points, at least 51 deletions, area at most 661/2304 < 7/24.')


if __name__ == '__main__':
    main()
