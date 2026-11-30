"""Independent bounded enumeration. Places the minimum at zero by translation."""
from itertools import combinations
import sys


def search(width, limit):
    best = {}
    def descend(points, sites, available, score):
        size = len(points)
        if size not in best or score > best[size][0]:
            best[size] = score, points
        if size == limit:
            return
        while available:
            bit = available & -available
            available ^= bit
            x = bit.bit_length() - 1
            blocked = 0
            gain = 0
            for y in points:
                blocked |= 1 << (2*x-y)
                if (x+y)%2 and (sites >> ((x+y)//2)) & 1:
                    gain += 1
            descend(points+(x,), sites | bit, available & ~blocked, score+gain)
    descend((0,),1,((1<<width)-1)^1,0)
    return best


if __name__ == "__main__":
    best = search(int(sys.argv[1]) if len(sys.argv)>1 else 29,
                  int(sys.argv[2]) if len(sys.argv)>2 else 10)
    for size, (score, points) in sorted(best.items()):
        assert not any((a+b)%2==0 and (a+b)//2 in points for a,b in combinations(points,2))
        print(size, score, points)

