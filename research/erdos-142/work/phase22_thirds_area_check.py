"""Independent exact iterated integral, with no polygon or trapezoid routines."""
from fractions import Fraction as Q
from itertools import combinations

epsilon=Q(1,10**8)
target=Q(1010575185645300989548748477863,3411677048878630000000000000000)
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

old=integral(Q(1,2),1,[line(0),line(Q(3,5),-1)],[line(Q(11,10),-1)])
old+=integral(Q(1,2),1,[line(0),line(Q(11,10)+epsilon,-1)],[line(Q(1,2)),line(Q(6,5),-1)])
old+=integral(0,Q(1,2),[line(Q(1,2)),line(Q(11,10)+epsilon,-1),line(Q(3,2)+epsilon,-2)],[line(1),line(Q(6,5),-1)])

odd=integral(epsilon,Q(3,10),[line(0)],[line(Q(1,2)),line(Q(3,5),-1)])
odd+=integral(Q(3,10),Q(2,5),[line(-Q(1,5),1)],[line(Q(1,2)),line(Q(3,5),-1)])
odd/=2

zero=Q(0)
C=Q(3,5)+epsilon
for j in range(20):
    x=Q(2*j+1,100)
    pos=(Q(3,10),0) if j<10 else (Q(1,5),Q(1,2))
    r0,s0=pos
    val=(1+epsilon)*(r0+s0*x)*(2*C-2*x)/(2*C-x)
    der=(1+epsilon)*((2*C-2*x)*s0/(2*C-x)-(r0+s0*x)*2*C/(2*C-x)**2)
    tangent=line(Q((10**8*(val-x*der))//1+2,10**8),Q((10**8*der)//1+1,10**8))
    roof=[line(Q(3,10))] if j<5 else [line(Q(2,5)),line(Q(1,5),1)]
    zero+=integral(Q(j,50),Q(j+1,50),[tangent],roof+[line(Q(3,5),-1)])
zero/=4
computed=old+odd+zero
assert computed==target and target>Q(29621,100000)
if __name__=="__main__":
    print("Old area",old)
    print("Two one-bit copies",odd)
    print("Zero-bit inner approximation",zero)
    print("Total",computed)
