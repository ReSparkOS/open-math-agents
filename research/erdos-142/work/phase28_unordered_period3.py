"""Check every order-three direction for an extra flat zero tag, with free heights.

Requires Python 3 and z3-solver. No verifier or polygon data is imported.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

try:
    import z3
except ImportError:
    sys.path.insert(0,str(Path(__file__).parent/'board-0086-review/lib'))
    import z3


e=Q(1,10**9)
L=A=Q(7,12)
B=Q(13,12)
H,h,half=Q(3,8),Q(1,4),Q(1,2)
C=L-e
cut=Q(3,67)
start=Q(1,12)+2*e-cut
tags=((0,0),(1,0),(0,1))


def strip(a,n):
    return z3.And(a>0,a<half,n>e,n<H,a+n<L,z3.Or(n<h,a>n-h+start))


def floor(a):
    s=a/2
    shoulder=z3.If(s>start,h+s-start,h)
    ceiling=z3.If(shoulder<H,shoulder,H)
    R=z3.If(ceiling<L-s,ceiling,L-s)
    return (1+e)*R*(C-a)/(C-s)


def old(x,y):
    s=x+y
    return z3.And(0<x,x<1,0<y,y<1,s<Q(29,24),z3.Or(
        z3.And(half<x,A<s,s<B,x-half+s-A>cut),
        z3.And(half<x,y<half-2*e,B+e<s),
        z3.And(x<half,half<y,B+e<s,x+s>1+half-e)))


def existing(x,y):
    cases=[old(x,y)]
    for i,j in tags:
        a=1-2*x+i
        n=2*(x+y)-i-j-2+L
        cases.append(z3.And(strip(a,n),True if i+j else n>floor(a)))
    return z3.Or(*cases)


def shift(x,k):
    t=x+Q(k%3,3)
    return z3.If(t<1,t,t-1)


def refute(label,*conditions):
    s=z3.SolverFor('QF_NRA')
    s.add(*conditions)
    res=s.check()
    if res!=z3.unsat:
        raise AssertionError((label,res,s.model() if res==z3.sat else s.reason_unknown()))
    print(label,'UNSAT')


def main():
    a,n=z3.Reals('abscissa level')
    x=(1-a)/2
    y=(1-L+a+n)/2
    patch=z3.And(n>e,n<Q(1,24),a>half+2*e-cut+n,a<half)
    refute('patch lies below the current score and inside the strip',patch,
           z3.Or(z3.Not(strip(a,n)),n>=floor(a)))
    for i,j in ((1,0),(0,1),(1,1),(1,2)):
        expected=patch if (i,j)==(1,0) else z3.BoolVal(False)
        lhs=z3.And(existing(shift(x,i),shift(y,j)),existing(shift(x,2*i),shift(y,2*j)))
        refute(f'direction ({i},{j}) exact footprint',strip(a,n),lhs!=expected)
    P=((Q(8,31),Q(14,31)),(Q(55,93),Q(14,31)),(Q(86,93),Q(14,31)))
    for i in range(3):
        p,q,r=P[(i+1)%3],P[i],P[(i+2)%3]
        assert all((v+w-2*t).denominator==1 for v,w,t in zip(p,r,q))
    chords=[sum((x-z)**2 for x,z in zip(P[(i+1)%3],P[(i+2)%3])) for i in range(3)]
    assert sum(chords)==Q(2,3)
    print('three physical chords squared',*chords,'sum',sum(chords))
    assert cut-2*e>Q(1,24)>e
    area=((cut-2*e)*(Q(1,24)-e)-(Q(1,24)**2-e**2)/2)/4
    print('excluded physical area',area,'lower and upper trillionths',int(area*10**12),-int(-area*10**12//1))


if __name__=='__main__':
    main()
