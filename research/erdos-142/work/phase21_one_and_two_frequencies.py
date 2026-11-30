"""An exact comparison of one- and two-frequency density increments in Z/5003Z."""
from bisect import bisect_left
from fractions import Fraction
from math import isqrt

P = 5003
MIN_LENGTH = 1667
A = (
    8,33,59,75,106,198,248,268,387,397,419,429,469,482,505,507,516,701,750,
    820,864,894,1001,1014,1017,1070,1106,1110,1247,1260,1263,1277,1321,1342,
    1357,1428,1443,1464,1474,1587,1648,1739,1764,1772,1785,1792,1835,1852,
    1924,1991,2008,2024,2037,2039,2088,2115,2169,2189,2219,2312,2326,2333,
    2396,2397,2425,2449,2465,2471,2494,2557,2581,2619,2621,2624,2626,2716,
    2760,2763,2844,2863,2887,2908,2937,2955,2956,2992,3016,3024,3027,3052,
    3085,3108,3177,3179,3212,3252,3256,3313,3323,3440,3494,3521,3526,3533,
    3643,3663,3700,3713,3807,3821,3842,3855,3948,3977,4061,4064,4084,4153,
    4160,4217,4295,4304,4316,4324,4401,4443,4515,4516,4552,4654,4673,4795,
    4814,4820,4850,4881,4918
)


def verify():
    assert all(P % n for n in range(2,isqrt(P)+1))
    cap = set(A)
    k = len(A)
    assert len(cap) == k == 137 and all(0 <= x < P for x in A)
    completions = {(2*x-y)%P for x in A for y in A if x != y}
    completions |= {((x+y)*pow(2,-1,P))%P for x in A for y in A if x != y}
    assert completions == set(range(P))-cap
    highest = Fraction(0)
    witness = None
    best_at_size = {MIN_LENGTH:0,1693:0}
    for d in range(1,(P+1)//2):
        # Opposite directions describe the same translated windows.
        inverse = pow(d,-1,P)
        q = sorted(x*inverse % P for x in cap)
        q += [x+P for x in q]
        for length in best_at_size:
            occupancy = max(bisect_left(q,q[i]+length,i,i+k)-i for i in range(k))
            best_at_size[length] = max(best_at_size[length],occupancy)
        for count in range(1,k+1):
            # The shortest arc through count consecutive occupied sites can
            # be extended to the minimum allowed length. Conversely, any
            # window containing count sites has at least this length.
            if count*highest.denominator <= MIN_LENGTH*highest.numerator:
                continue
            shortest = min(q[i+count-1]-q[i]+1 for i in range(k))
            length = max(MIN_LENGTH,shortest)
            if count*highest.denominator > length*highest.numerator:
                highest = Fraction(count,length)
                start = next(q[i] for i in range(k) if q[i+count-1]-q[i]+1 <= length)
                witness = start*d%P,d,length,count
    assert highest == Fraction(23,562) and best_at_size == {1667:67,1693:69}
    a,d,length,count = witness
    assert sum((a+i*d)%P in cap for i in range(length)) == count
    radius = 1450
    def inside(x,f):
        return (f*(x-8)+radius)%P <= 2*radius
    neighborhood = {x for x in range(P) if inside(x,63) and inside(x,159)}
    occupied = len(cap & neighborhood)
    assert (occupied,len(neighborhood)) == (71,1693)
    required = Fraction(3*k,2*P)
    assert highest < required < Fraction(occupied,len(neighborhood))
    print("cap and complement certified", k, len(completions))
    print("best density over all windows of length at least",MIN_LENGTH,highest,"witness",witness)
    print("fixed-length maximum counts",best_at_size)
    print("two-frequency window",occupied,len(neighborhood))


if __name__ == "__main__":
    verify()

