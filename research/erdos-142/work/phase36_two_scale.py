"""Exact simultaneous-gap masses on regular combs, using two independent row counts."""
from fractions import Fraction as Q
from math import ceil

LENGTH = Q(1,4)
THETA = LENGTH**2


def occupied_by_intersection(m, w):
    # The input intervals sit in (0,1/4). In the tested positive step range
    # a wrapped component is disjoint from the other two intervals.
    base = [(Q(i,m),(i+LENGTH)/m) for i in range(m//4)]
    shifts = [w, 0, -w]
    pointers = [0,0,0]
    total = Q(0)
    while max(pointers) < len(base):
        left = max(base[i][0]+s for i,s in zip(pointers,shifts))
        ends = [base[i][1]+s for i,s in zip(pointers,shifts)]
        right = min(ends)
        total += max(0,right-left)
        pointers = [i+(end==right) for i,end in zip(pointers,ends)]
    return total


def square_mass(m, a):
    assert m%4==0 and 0<a<Q(1,8)
    by_index, by_intersection, steps = Q(0), Q(0), Q(0)
    for k in range(ceil(m*a)+1):
        lo = max(0,(k-a)/m)
        hi = min(a,(k+a)/m)
        if hi<=lo:
            continue
        split = min(hi,max(lo,Q(k,m)))
        for lower,upper in [(lo,split),(split,hi)]:
            if upper<=lower:
                continue
            middle = (lower+upper)/2
            conditional = max(0,m//4-2*k)*max(0,LENGTH-2*abs(m*middle-k))/m
            independent = occupied_by_intersection(m,middle)
            assert conditional == independent
            weight = 2*(upper-lower)
            steps += weight
            by_index += weight*conditional
            by_intersection += weight*independent
    assert by_index == by_intersection
    assert max(0,THETA-8*a)*steps <= by_index <= THETA*steps
    assert abs(steps-4*a*a) <= 4*a/m
    return by_index, steps


def main():
    for m in (4,16,64,256,512):
        for a in (Q(1,16*m),Q(1,64)):
            low,_ = square_mass(m,2*a/3)
            high,steps = square_mass(m,a)
            assert 0<low<=high
            if a<Q(1,2*m):
                assert steps == 2*a/m
            print("M", m, "a", a, "disk-mass lower",low,"upper",high,
                  "outer-square step length",steps)


if __name__=="__main__":
    main()

