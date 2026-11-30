"""Independent cap test for the 114-letter sample, with simultaneous updates."""
from fractions import Fraction as F
from itertools import combinations, product
from phase15_finite_group_transfer import physical_piece

def published_maximum():
    # Phase-boundary lines have slopes 0, -1, -2 and intercepts in (1/12)Z.
    # Their intersections and the vertical seams have abscissas in (1/24)Z.
    # A 1/48 horizontal step sees every side and slab. All boundary heights
    # on these slices lie in (1/48)Z, so 1/96 sees every boundary and gap.
    p = 19
    unit = 96*p
    best = 0
    for u in range(0,96,2):
        for v in range(96):
            count = 0
            for x in range(u,unit,96):
                for y in range(v,unit,96):
                    s = x+y
                    if 2*x >= unit:
                        count += (2*unit < 3*s and 6*s <= 7*unit or
                                  2*y < unit and 7*unit < 6*s and 12*s <= 17*unit)
                    else:
                        count += (2*y >= unit and 7*unit < 6*s and
                                  12*s <= 17*unit and 2*(2*x+y) > 3*unit)
            best = max(best,count)
    assert best == 113
    print("published template maximum",best,"on the complete 48 by 96 phase test")

def verify():
    p = 19
    points = [v for v in product(range(p),repeat=2)
              if physical_piece((18*v[0]+13)/F(18*p),(18*v[1]+2)/F(18*p)) is not None]
    index = {v:i for i,v in enumerate(points)}
    rows = []
    half = pow(2,-1,p)
    for i,j in combinations(range(len(points)),2):
        x,z = points[i],points[j]
        center = tuple((a+b)*half%p for a,b in zip(x,z))
        if center in index:
            rows.append((i,index[center],j))
    assert (len(points),len(rows)) == (114,1804)
    for cap,expected in [(558,False),(559,True)]:
        heights = [cap]*len(points)
        rounds = 0
        while min(heights) >= 0:
            replacement = heights.copy()
            for left,middle,right in rows:
                replacement[middle] = min(replacement[middle],(heights[left]+heights[right]-1)//2)
            if replacement == heights:
                break
            heights = replacement
            rounds += 1
        success = min(heights)>=0
        assert success == expected
        if success:
            assert all(heights[x]+heights[z]>=2*heights[y]+1 for x,y,z in rows)
            mean = F(sum(heights),len(heights))
            var = sum((h-mean)**2 for h in heights)/len(heights)
            assert var == F(109549433,12996)
        print("height cap",cap,"verified feasible" if success else "forced negative",
              "after",rounds,"simultaneous rounds")

if __name__ == "__main__":
    published_maximum()
    verify()

