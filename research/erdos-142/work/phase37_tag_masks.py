"""Rational band, tag and area checks for the position-dependent seam.

The complete physical old-row proof is in TiltedSeamReturn.lean. This script
checks its numerical separations and integrates the three physical patches.
"""
from fractions import Fraction as F
from itertools import product


a, b, c, tau, eta = F(1, 2), F(79, 100), F(129, 200), F(1, 25), F(1, 10**8)
L = F(153, 265)
joint = F(2971430496001119, 10**16)


def mass_from(left):
    intersection = (2*b-tau*(1-2*c))/(2+tau)
    right = b-eta/2
    assert left < intersection < right
    roof = lambda x: min(tau*(1+x-2*c), 2*(b-x))
    assert roof(left) > eta
    return sum((r-l)*(roof(r)+roof(l)-2*eta)/2
               for l,r in zip((left,intersection),(intersection,right)))


def open_overlap(lo, hi, left, right):
    return max(lo,left) < min(hi,right)


def old_bands():
    # Lower old P0 at y<1/50 has x>L-y; all other old (half-)lifts have
    # y>(1-L)/2, or y>1/2. Upper-right P1 at low y requires x+y>L+1/2.
    assert L-F(1,50)>F(11,20) and (1-L)/2>F(1,50)
    assert 1+F(1,50)<L+F(1,2)
    # As y runs over [1/2,13/25), P0 has .5<x<L<.6, P1 has y<.5,
    # and P2 with x<.5 and x+y>L+.5 is impossible. Old lower tagged
    # lifts have y<.5, upper ones exceed .5+(1-L)/2 or .5+(1-9/848)/2.
    assert L<F(3,5) and F(13,25)<L
    assert F(13,25)<F(1,2)+(1-L)/2
    assert F(13,25)<F(1,2)+(1-F(9,848))/2


def check_mixed():
    ymax=tau*(1+b-2*c)
    assert ymax==F(1,50)
    for endpoint_tag, min_x in [((0,0),a), ((1,1),a), ((0,1),2*b-1)]:
        i,j=endpoint_tag
        # p = middle base - endpoint lift, modulo 1. On a bad row
        # 0 <= middle Y - endpoint Y/2 < ymax, hence 0 <= old y < ymax
        # for j=0 or 1/2 <= old y < 1/2+ymax for j=1.
        xlo, xhi=a-(b+i)/2,b-(min_x+i)/2
        must_be=(F(11,20),1) if j==0 else (F(1,2),F(3,5))
        assert all(not open_overlap(xlo+w,xhi+w,*must_be) for w in (0,1))
        print('mixed band excludes tag',endpoint_tag,'base x >',min_x,
              'unwrapped old-x range',str(xlo),str(xhi))
    # A multi-new directed midpoint has no carry in the base on either
    # axis. The two endpoint tag bits on each axis must then agree.
    for scale in (b-a,ymax):
        assert 2*scale<1
    for i,j,k in product((0,1),repeat=3):
        if (i+k-2*j)%2==0:
            assert i==k


def main():
    old_bands()
    check_mixed()
    gross=(2*mass_from(a)+mass_from(2*b-1))/4
    cost=tau*(1-c)**2/2
    assert joint+gross-cost>F(29743751,10**8)
    print("gross physical addition",gross,"crop upper bound",cost)
    print("net area gain >=",gross-cost,"=",format(float(gross-cost),".15f"))
    print("resulting physical area >=",joint+gross-cost,"=",format(float(joint+gross-cost),".15f"))


if __name__=="__main__":
    main()
