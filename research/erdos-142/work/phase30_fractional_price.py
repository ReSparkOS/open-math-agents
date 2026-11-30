"""Exact checks for horizontal deletion pricing on the flat tile.

No project verifier is imported. --geometry additionally uses z3-solver.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import gcd

E=Q(1,10**9)
M=1_000_001
COUNT=(M-9)//2+1
Y=Q(13,40)
L=Q(7,12)
HALF=Q(1,2)
B=Q(13,12)
CAP=Q(29,24)
DELTA=Q(3,67)


def verify_amounts():
    step=Q(1,M*M)
    assert M%2==1 and COUNT==499997
    assert step<Q(2,M*(M+2)) and step<Q(1,2*M)
    assert Y-Q(1,3)-E>Q(1,9)-Q(1,8)+E/2
    assert Y+E<Q(1,3) and Y-E>Q(5,24)
    gaps=[B-HALF-Y,CAP-HALF-Y]
    assert gaps==[Q(31,120),Q(23,60)]
    for t in gaps:
        assert t.denominator%2==0 and gcd(t.numerator,t.denominator)==1
        assert Q(1,t.denominator*M)>step+2*E
    height=2*E
    donor=step/2*height
    addition=COUNT*donor
    assert donor/addition==Q(1,COUNT)
    fraction=1-3*E*M*M/COUNT
    assert fraction>Q(99399,100000)
    global_gap=3*E/16-E*E/8
    patch=(Q(1,4)-E)**2/8
    print('number of canonical periods',COUNT,'first',9,'last',M)
    print('donor area',donor,'proposed additions area',addition)
    print('canonical-only best eviction/addition coefficient on this block',donor/addition)
    print('necessary true eviction/addition coefficient for these additions',fraction)
    print('whole physical zero-candidate area in the band',patch)
    print('whole-band additive eviction error',global_gap)


def verify_geometry():
    try:
        import z3
    except ImportError:
        import sys
        from pathlib import Path
        sys.path.insert(0,str(Path(__file__).parent/'board-0086-review/lib'))
        import z3
    x,y=z3.Reals('x y')
    s=x+y
    old=z3.And(s<CAP,z3.Or(z3.And(x>HALF,s>L,s<B,x-HALF+s-L>DELTA),
                                  z3.And(x>HALF,y<HALF-2*E,s>B+E)))
    a=2-2*x
    n=2*s-Q(29,12)
    odd=z3.And(x>Q(3,4),x<1,y>0,y<HALF,0<a,a<HALF,E<n,n<Q(1,4),a+n<L)
    valid=z3.And(HALF<x,x<1,Q(5,24)<y,y<Q(1,3))
    except_slits=z3.And(z3.Or(s<B,s>B+E),z3.Or(s<CAP,s>CAP+E/2))
    solver=z3.SolverFor('QF_NRA')
    solver.add(valid,except_slits!=z3.Or(old,odd))
    assert solver.check()==z3.unsat
    # On the left half, the whole zero-insertion strip at these ordinates
    # is exactly this little triangle. Every point misses the old score.
    a,n=z3.Reals('a n')
    c=L-E; start=Q(1,12)+2*E-DELTA
    shoulder=z3.If(a/2>start,Q(1,4)+a/2-start,Q(1,4))
    high=z3.If(shoulder<Q(3,8),shoulder,Q(3,8))
    roof=z3.If(high<L-a/2,high,L-a/2)
    strip=z3.And(0<a,a<HALF,E<n,n<Q(3,8),a+n<L,z3.Or(n<Q(1,4),a>n-Q(1,4)+start))
    y=(1-L+a+n)/2
    inside=z3.And(strip,Q(5,24)<y,y<Q(1,3))
    triangle=z3.And(a>0,n>E,a+n<Q(1,4))
    solver=z3.SolverFor('QF_NRA')
    solver.add(z3.Or(inside!=triangle,z3.And(triangle,n*(c-a/2)>=(1+E)*roof*(c-a))))
    assert solver.check()==z3.unsat
    print('right semicircle minus two slits and left triangle geometry: both UNSAT')


if __name__=='__main__':
    arg=ArgumentParser(description=__doc__)
    arg.add_argument('--geometry',action='store_true')
    opt=arg.parse_args()
    verify_amounts()
    if opt.geometry:verify_geometry()
