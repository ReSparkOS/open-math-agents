"""Check the translated four-point period-five obstruction on the physical flat tile."""
from fractions import Fraction as Q
from phase28_unordered_period3 import (L,e,cut,half,start,strip,existing,refute,floor,z3)


def main():
    a,n=z3.Reals('abscissa level')
    x,y=(1-a)/2,(1-L+a+n)/2
    r,s=Q(1,20),Q(7,40)
    patch=z3.And(Q(1,5)<a,a<Q(2,5),e<n,n<s,z3.Or(n<r,a>n+Q(3,20)+start))
    ps=[z3.If(x+Q(j,5)<1,x+Q(j,5),x+Q(j,5)-1) for j in [1,2,3]]
    partners=z3.And(*(existing(u,y) for u in ps))
    refute('all translates of this ordered four-site pattern',
           strip(a,n),partners!=patch)
    refute('added point strictly misses the existing score',patch,
           z3.Or(z3.Not(strip(a,n)),n>=floor(a)))
    qx,qy=Q(3,8),Q(43,120)
    aq,nq=1-2*qx,2*qx+2*qy-2+L
    assert (aq,nq)==(Q(1,4),r)
    assert Q(1,5)<aq<Q(2,5) and e<nq<s and aq>nq+Q(3,20)+start
    xs=[qx+Q(j,5) for j in range(4)]
    incidence=[0]*4
    rhs=0
    for j,(i,k) in enumerate(((2,3),(0,2),(1,3),(0,1))):
        assert (xs[i]+xs[k]-2*xs[j]).denominator==1
        incidence[i]+=1
        incidence[k]+=1
        incidence[j]-=2
        rhs+=(xs[i]-xs[k])**2
    assert incidence==[0]*4 and rhs==Q(2,5)
    assert Q(1,5)<r+Q(3,20)+start and s+Q(3,20)+start<Q(2,5)
    area=((r-e)/5+(s-r)*(Q(2,5)-Q(3,20)-start-(r+s)/2))/4
    print('physical abscissae',*xs,'common ordinate',qy)
    print('Farkas coefficients',*incidence,'contradict required gain',rhs)
    print('translation area',area,'lower and upper trillionths',int(area*10**12),-int(-area*10**12//1))


if __name__=='__main__':
    main()
