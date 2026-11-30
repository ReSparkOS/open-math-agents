"""Search cropped flat inner cells and all finite outer cells for a height obstruction."""
import argparse
import random
from fractions import Fraction as F
from itertools import combinations
from seam_seven_point_referee import read_trapezoids


def contains(cells, x, y):
    return any(l < x < r and a*x+b < y < c*x+d for l,r,a,b,c,d in cells)


def core(points, rows):
    while points:
        remaining = {p for p in points if any(a in points and b in points for a,b in rows[p])}
        if remaining == points:
            break
        points = remaining
    return points


def search(n, qx, qy, trials):
    old = read_trapezoids('HorizonCornerBase.lean')
    outer = read_trapezoids('SeamPoleMass.lean')
    occupied = set()
    for i in range(n):
        x = (qx + F(i,n)) % 1
        for j in range(n):
            y = (qy + F(j,n)) % 1
            if contains(outer,x,y) or (F(13,50)*(x-F(191,300)) < y and contains(old,x,y)):
                occupied.add((i,j))
    if (0,0) in occupied:
        raise ValueError('Candidate already belongs to this retained subset')
    occupied.add((0,0))
    sums = {}
    for a,b in combinations(sorted(occupied),2):
        key = ((a[0]+b[0])%n,(a[1]+b[1])%n)
        sums.setdefault(key,[]).append((a,b))
    rows = {p:sums.get((2*p[0]%n,2*p[1]%n),[]) for p in occupied}
    full = core(occupied,rows)
    print('occupied including candidate:',len(occupied),'surviving core:',len(full))
    if not full:
        return
    rng = random.Random(142)
    best = full
    for _ in range(trials):
        current = full
        order = sorted(full)
        rng.shuffle(order)
        for p in order:
            if p in current:
                reduced = core(current-{p},rows)
                if reduced:
                    current = reduced
        if len(current) < len(best):
            best = current
    print('smallest found:',len(best))
    assert (0,0) in best
    for p in sorted(best):
        endpoints = next(pair for pair in rows[p] if all(a in best for a in pair))
        print(p,'<-',endpoints)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--modulus',type=int,default=18)
    parser.add_argument('--x',type=F,default=F(26,100))
    parser.add_argument('--y',type=F,default=F(503,1000))
    parser.add_argument('--trials',type=int,default=60)
    args = parser.parse_args()
    search(args.modulus,args.x,args.y,args.trials)
