"""Independent exact iterated integral, with no polygon or trapezoid routines."""
from fractions import Fraction as Q
from itertools import combinations

epsilon=Q(1,10**8)
target=Q(68168724685422274879585541960747,230797771010019000000000000000000)
def line(intercept=0,slope=0):
    return Q(intercept),Q(slope)

def integral(left,right,lower,upper):
    """Integral of positive min(upper)-max(lower), all functions affine."""
    cuts={Q(left),Q(right)}
    for (u,v),(w,z) in combinations(lower+upper,2):
        if v!=z:
            cross=(w-u)/(v-z)
            if left<cross<right:
                cuts.add(cross)
    endpoints=sorted(cuts)
    acc=Q(0)
    for l,r in zip(endpoints,endpoints[1:]):
        m=(r+l)/2
        width=min(a+b*m for a,b in upper)-max(a+b*m for a,b in lower)
        acc+=(r-l)*max(width,0)
    return acc

old=integral(Q(1,2),1,[line(0),line(Q(5,8),-1)],[line(Q(9,8),-1)])
old+=integral(Q(1,2),1,[line(0),line(Q(9,8)+epsilon,-1)],[line(Q(1,2)),line(Q(5,4),-1)])
old+=integral(0,Q(1,2),[line(Q(1,2)),line(Q(9,8)+epsilon,-1),line(Q(3,2)+epsilon,-2)],[line(1),line(Q(5,4),-1)])

odd=integral(epsilon,Q(1,32),[line(0)],[line(Q(1,2),-Q(38,25))])
odd+=integral(Q(1,32),Q(1,4),[line(0)],[line(Q(1,2),-1)])
odd+=integral(Q(1,4),Q(5,16),[line(-Q(1,8),1)],[line(Q(1,2),-1)])
odd/=2

zero=Q(0)
C=Q(1,2)+epsilon
for j in range(18):
    x=Q(2*j+1,96)
    pos=(Q(1,4),0) if j<12 else (Q(1,8),Q(1,2))
    r0,s0=pos
    val=(1+epsilon)*(r0+s0*x)*(2*C-2*x)/(2*C-x)
    der=(1+epsilon)*((2*C-2*x)*s0/(2*C-x)-(r0+s0*x)*2*C/(2*C-x)**2)
    tangent=line(Q((10**8*(val-x*der))//1+2,10**8),Q((10**8*der)//1+1,10**8))
    roof=[line(Q(1,4))] if j<6 else [line(Q(5,16)),line(Q(1,8),1)]
    zero+=integral(Q(j,48),Q(j+1,48),[tangent],roof+[line(Q(1,2),-1)])
zero/=4
computed=old+odd+zero
assert computed==target and target>Q(29536,100000)
if __name__=="__main__":
    print("Old area",old)
    print("Two one-bit copies",odd)
    print("Zero-bit inner approximation",zero)
    print("Total",computed)
