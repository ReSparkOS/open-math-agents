"""Check overlapping modular witnesses and the sharp scalar defect-spacing bound."""

from fractions import Fraction
from itertools import product


def maximal_required_gap(run):
    return Fraction((run+1)**2//4,2)


def switching_tags():
    m = 11
    tags = {1:{0},2:{0},3:{0,1},4:{0},5:{1}}
    selected = {j+t*m for j,row in tags.items() for t in row}
    heights = {x: Fraction((x%m-3)**2,2*m*m) for x in selected}
    checked = 0
    for p,y,q in product(selected,repeat=3):
        if (p+q-2*y)%(2*m)==0:
            gain = heights[p]+heights[q]-2*heights[y]
            assert gain >= Fraction((p-q)**2,4*m*m)
            checked += 1
    base = set(tags)
    restricted_sum = {(p+1)%m for p in selected if (p+2)%(2*m) in selected}
    good = base & restricted_sum
    centers = {j: tags[j-1]&tags[j+1] for j in (2,3,4)}
    assert good == {2,3,4} and not set.intersection(*centers.values())
    assert max(heights.values())-min(heights.values()) == maximal_required_gap(3)/(m*m)
    print(f"modulus={2*m} physical_points={len(selected)} ordered_rows={checked} "
          f"good={sorted(good)} witness_tags={centers} height_osc={max(heights.values())}")


def sharp_scalar_spacing():
    for period in range(2,101):
        y = [Fraction(-i*(period-i),2) for i in range(period)]
        diff = [y[(i-1)%period]+y[(i+1)%period]-2*y[i] for i in range(period)]
        assert diff == [1-period]+[1]*(period-1)
        assert max(y)-min(y) == maximal_required_gap(period-1)
        assert maximal_required_gap(period) > max(y)-min(y)
    print("sharp_scalar_periods=2..100")


if __name__ == "__main__":
    switching_tags()
    sharp_scalar_spacing()
