"""Compare smoothed and raw shift overlap on maximum caps in small prime cycles.

All non-singleton sets have an affine copy containing 0 and 1. The search
visits every such progression-free subset in increasing order. Exact
integer dot products give both the raw and the centered profile scores.
"""
from fractions import Fraction
from collections import Counter

def maximum_caps(p):
    half = pow(2, -1, p)
    def completions(x, y):
        return sum(1 << z for z in {(2*x-y)%p, (2*y-x)%p, ((x+y)*half)%p})
    exclude = [[completions(x,y) if x != y else 0 for y in range(p)] for x in range(p)]
    best, winners = 0, []
    def search(points, allowed):
        nonlocal best, winners
        if len(points) > best:
            best, winners = len(points), []
        if len(points) == best:
            winners.append(points)
        while allowed and len(points) + allowed.bit_count() >= best:
            bit = allowed & -allowed
            allowed ^= bit
            x = bit.bit_length()-1
            remaining = allowed
            for y in points:
                remaining &= ~exclude[x][y]
            search(points+(x,), remaining)
    search((0,1), ((1 << p)-4) & ~exclude[0][1])
    return winners

def compare(p):
    winners = maximum_caps(p)
    k = len(winners[0])
    extrema = [None, None]
    missed = 0
    witness = None
    for A in winners:
        assert all((2*y-x)%p not in A for x in A for y in A if x!=y)
        C = [sum((x+t)%p in A for x in A) for t in range(p)]
        energy = sum(x*x for x in C)
        dots = [sum(x*C[(t+d)%p] for t,x in enumerate(C)) for d in range(p)]
        peak_shifts = [d for d in range(1,p) if dots[d] == max(dots[1:])]
        raw_peak = max(C[1:])
        if max(C[d] for d in peak_shifts) < raw_peak:
            missed += 1
            if witness is None:
                witness = A, peak_shifts, [C[d] for d in peak_shifts], raw_peak
        for d in range(1,p):
            assert 2*C[d] <= k
            if 4*C[d] > k:
                continue
            dot = dots[d]
            scores = [Fraction(dot,energy), Fraction(p*dot-k**4,p*energy-k**4)]
            for j,value in enumerate(scores):
                if extrema[j] is None or value > extrema[j][0]:
                    extrema[j] = value, Fraction(C[d], k), d, A
    print(p,k,len(winners),extrema,"misses",missed,"example",witness)
    return missed


def window_test():
    p, length = 53, 17
    directions = range(1,(p+1)//2)
    histogram = Counter()
    for points in maximum_caps(p):
        A = set(points)
        k = len(A)
        C = [sum((x+d)%p in A for x in A) for d in range(p)]
        H = {d: sum(C[t]*C[(t+d)%p] for t in range(p)) for d in directions}
        peak = max(H.values())
        # 90 percent of the excess over the spatial mean k^4/p.
        assert p*peak > k**4
        shortlist = [d for d in directions if 10*p*H[d] >= 9*p*peak+k**4]
        def largest_window(d):
            return max(sum((a+j*d)%p in A for j in range(length)) for a in range(p))
        best = {d: largest_window(d) for d in directions}
        restricted = max(best[d] for d in shortlist)
        unrestricted = max(best.values())
        histogram[restricted,unrestricted] += 1
    assert histogram == {(6,7):440,(7,7):110,(5,7):110,(8,8):110}
    print("maximum occupancies in length-17 windows (shortlist, unrestricted)",histogram)

if __name__ == "__main__":
    for p in (11,13,17,19,23,29,31,37,41,43,47):
        assert compare(p) == 0
    assert compare(53) == 110
    window_test()

