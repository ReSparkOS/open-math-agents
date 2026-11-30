"""Check actual modular rows on finite samples of the critical-cut construction.

Uses ordinary integer coordinates. One doubled grid step is two physical grid
steps. The rank advantage is checked by cross multiplication before powering.
"""
from itertools import combinations_with_replacement

def audit(m):
    assert m % 24 == 0 and 2 * m < 100000
    side = 2 * m
    old = set()
    for x in range(1, side):
        for y in range(1, side):
            s = x + y
            lower = 2*x > side and 2*side < 3*s and 6*s < 7*side
            right = 2*x > side and 2*y < side
            left = 2*x < side and 2*y > side and 2*(2*x+y) > 3*side
            upper = 6*s > 7*side and (left or right)
            if 24*s < 31*side and (lower or upper):
                old.add((x, y))

    h = m // 4
    cap = 100000 * (5*m//12) + m
    bases = {}
    lifts = {}
    for x in range(1, m):
        for y in range(1, m):
            a = m-x
            n = x+y-19*m//12
            if not 0 < n < h:
                continue
            denom = cap-100000*a
            bases[x,y] = (n, denom)
            tags = [(1,0), (0,1)]
            if 3*a < m and 100000*n*(2*cap-100000*a) > 2*100001*h*denom:
                tags.append((0,0))
            for i,j in tags:
                lifts[x+i*m,y+j*m] = ((x,y), (i,j))
    assert old.isdisjoint(lifts)
    odd = zero = inside = 0
    for (x,y),(n,denom) in bases.items():
        for px,py in old:
            assert ((2*x-px) % side, (2*y-py) % side) not in old
        for (qx,qy),(base,tag) in lifts.items():
            if ((2*x-qx) % side, (2*y-qy) % side) not in old:
                continue
            en,ed = bases[base]
            assert 100000*en*denom >= 100001*n*ed
            if tag == (0,0):
                zero += 1
            else:
                odd += 1
    for ((x,y),(v,i)), ((z,t),(w,j)) in combinations_with_replacement(lifts.items(), 2):
        xx, yy = (x+z) % side, (y+t) % side
        if xx % 2 or yy % 2 or (xx//2,yy//2) not in bases:
            continue
        assert i == j and v[0]+w[0] == xx and v[1]+w[1] == yy
        inside += 1
    print("doubled grid",m,"old",len(old),"bases",len(bases),"physical lifts",len(lifts),
          "one-bit/zero mixed returns",odd,zero,"all-new endpoint pairs",inside)
    return zero

if __name__ == "__main__":
    assert sum(audit(m) for m in (24,48,72,96)) > 0

