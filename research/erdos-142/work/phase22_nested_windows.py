"""Nested-window certificates on the 137-point cap in Z/5003.

python work/phase22_nested_windows.py
python work/phase22_nested_windows.py --referee  # independent NumPy exhaust
The C++ optimizer takes the space-separated cap list on standard input.
"""

import sys
from fractions import Fraction

from phase21_one_and_two_frequencies import A, P


def dist(t):
    return min(t % P, (-t) % P)


def box(center, constraints):
    return {x for x in range(P) if
            all(dist(f*(x-center)) <= radius for f, radius in constraints)}


def main():
    cap = set(A)
    assert all((2*y-x) % P not in cap for x in cap for y in cap if x != y)
    parent = box(8, [(63,1450), (159,1450)])
    assert (len(parent), len(parent & cap)) == (1693,71)
    target = Fraction(3*71,2*1693)
    reuse = box(2305, [(63,503), (159,1436)])
    assert reuse <= parent and (len(reuse),len(reuse&cap)) == (579,36)
    print("reuse witness 36/579; target",target)

    best, winner = Fraction(0), None
    for f in range(1,(P+1)//2):
        if f in (63,159):
            continue
        shells = sorted((dist(f*(x-8)),x in cap) for x in parent)
        k = 0
        for n,(s, occupied) in enumerate(shells,1):
            k += occupied
            if n < 565 or (n<len(shells) and shells[n][0]==s):
                continue
            if k*best.denominator > n*best.numerator:
                best, winner = Fraction(k,n), (f,s,k,n)
    assert best == Fraction(37,565) and winner == (71,837,37,565)
    standard = box(166, [(63,1210),(159,1210),(1362,1210)])
    moves = [dist(f*(166-8)) for f in (63,159)]
    assert max(moves)+1210 <= 1450
    assert standard <= parent and (len(standard),len(standard&cap)) == (569,36)
    smaller = box(166, [(63,1204),(159,1204),(1362,1204)])
    assert smaller <= standard and (len(smaller),len(smaller&cap)) == (565,36)
    assert Fraction(36,579)<target<Fraction(36,569)<best
    print("fixed parent plus centered third arc: optimum",best,"witness",winner)
    print("common-radius regular child: center 166, cutoff 1210, frequencies 63,159,1362;"
          " parent displacements",moves,"occupied 36/569")
    # With a half-integer cutoff r, each bin crosses at most twice the change
    # in r integer shells. Each of the 3 frequencies has at most two sites
    # per shell. For chord dilation |v|<=1/300, dr/dv<=2P/3 as below.
    assert Fraction(2421,2*P) < Fraction(3,10)
    assert (Fraction(301,300)*Fraction(13,16))**2 < Fraction(3,4)
    assert 8*P < 300*569
    print("rank-three common-radius slope bound 8p =",8*P,"<",300*569)
    if "--referee" in sys.argv:
        referee(cap,parent)
        short_combinations(cap,parent)


def referee(cap, parent):
    """Directly compare every admissible pair of radii against 36/579.

    This version sweeps the second radius, counts all occupancies by compressed
    two-dimensional prefix sums, and tests every legal pair of integer cutoffs.
    It does not remove any shells based on whether their occupancy changed.
    """
    import numpy as np
    limit = 1450
    grid = np.arange(limit+1)
    x = np.arange(P)
    centered = lambda v: np.minimum(v % P, (-v) % P)
    ox, oy = centered(63*x), centered(159*x)
    domain = (ox<=limit) & (oy<=limit)
    def cum2d(arr):
        return arr.cumsum(axis=0, dtype=np.int32).cumsum(axis=1, dtype=np.int32)
    area = np.zeros((limit+1,limit+1),dtype=np.int16)
    np.add.at(area,(oy[domain],ox[domain]),1)
    area = cum2d(area)
    # Include smaller windows to find the greatest volume at the target density.
    lo = np.array([np.searchsorted(row,450) for row in area])
    out = np.array(sorted(set(range(P))-parent))
    occupied = np.array(sorted(cap&parent))
    tested, tied = 0, 0
    largest, best_window = 0, None
    for c in parent:
        dx,dy = ox[(out-c)%P],oy[(out-c)%P]
        allowed = np.full(limit+1,limit,dtype=np.int32)
        keep = dy<=limit
        np.minimum.at(allowed,dy[keep],dx[keep]-1)
        allowed = np.minimum.accumulate(allowed)
        ys = np.flatnonzero(lo<=allowed)
        if ys.size == 0:
            continue
        dx,dy = ox[(occupied-c)%P],oy[(occupied-c)%P]
        bx,by = np.unique(dx),np.unique(dy)
        compressed = np.zeros((len(by)+1,len(bx)+1),dtype=np.int16)
        np.add.at(compressed,(1+np.searchsorted(by,dy),1+np.searchsorted(bx,dx)),1)
        counts = cum2d(compressed)
        ix,iy = np.searchsorted(bx,grid,side="right"),np.searchsorted(by,grid,side="right")
        for s in ys:
            segment = slice(lo[s],allowed[s]+1)
            n = area[s,segment]
            k = counts[iy[s],ix[segment]]
            margin = (579*k-36*n)[n>=565]
            assert not np.any(margin>0)
            tested += margin.size
            tied += np.count_nonzero(margin==0)
            win = np.flatnonzero((n>largest) & (2*1693*k>=213*n))
            if win.size:
                j = win[-1]
                largest = int(n[j])
                best_window = (c,int(lo[s]+j),int(s),int(k[j]),largest)
    assert tested == 64666154 and tied > 0
    print("independent direct comparisons:",tested,"legal parameter triples;",
          tied,"attain density 36/579")
    assert largest>=450
    print("maximum old-frequency volume reaching the second 3/2 gain:",best_window)


def short_combinations(cap,parent):
    """Enumerate all common-radius standard children from two old frequencies
    plus a linear combination of total signed coefficient length up to 14."""
    import numpy as np
    x = np.arange(P,dtype=np.int32)
    centered = lambda v: np.minimum(v % P,(-v) % P)
    old = np.maximum(centered(63*x),centered(159*x))
    centers = np.array(sorted(parent),dtype=np.int32)
    outside = np.array(sorted(set(range(P))-parent),dtype=np.int32)
    occupied = np.array(sorted(cap&parent),dtype=np.int32)
    off = ((outside[:,None]-centers)%P).astype(np.int16)
    on = ((occupied[:,None]-centers)%P).astype(np.int16)
    winners = []
    for length in range(1,15):
        for a in range(length+1):
            for b in sorted({length-a,a-length}):
                if a==0 and b<=0:
                    continue
                f = dist(a*63+b*159)
                if f in (0,63,159):
                    continue
                d = np.maximum(old,centered(f*x))
                n = np.bincount(d,minlength=2502).cumsum()
                start = int(np.searchsorted(n,565))
                stop = np.minimum(1450,d[off].min(axis=0)-1)
                for j in np.flatnonzero(stop>=start):
                    k = np.bincount(d[on[:,j]],minlength=2502).cumsum()
                    interval = slice(start,stop[j]+1)
                    hits = np.flatnonzero(2*1693*k[interval]>=213*n[interval])
                    if hits.size:
                        radius = int(start+hits[0])
                        winners.append((a,b,int(centers[j]),radius,int(k[radius]),int(n[radius])))
    assert winners == [(9,5,166,1204,36,565),(9,5,324,1204,36,565),(9,5,2870,1211,36,571)]
    print("short oblique frequencies: no coefficient length <=13 passes; "
          "only 9*63 + 5*159 passes at 14; witnesses",winners)


if __name__ == "__main__":
    main()
