"""Independent exact inner area for the selected rational slant tile.

Slices the doubled chart in n, inverts a polynomial score in a on each
interval, and measures the old pieces by rational polygon clipping.
"""
from fractions import Fraction as Q
from math import isqrt
from phase9_three_lift_certificate import polygon,area


def positive_length(a,b,A,B,C):
    """A conservative length of the set where A*x²+B*x+C > 0 in (a,b)."""
    if b<=a: return Q(0)
    overlap=lambda l,r:max(Q(0),min(b,r)-max(a,l))
    if not A:
        if B>0: return overlap(-C/B,b)
        if B<0: return overlap(a,-C/B)
        return b-a if C>0 else Q(0)
    disc=B*B-4*A*C
    if disc<=0: return b-a if A>0 else Q(0)
    scale=10**12
    below=Q(isqrt((disc.numerator*scale**2)//disc.denominator),scale)
    above=below+Q(1,scale)
    # For positive curvature retain the tails outside both exact roots;
    # for negative curvature retain an inner approximation between them.
    rad=above if A>0 else below
    u,v=sorted(((-B-rad)/(2*A),(-B+rad)/(2*A)))
    if A>0: return overlap(a,u)+overlap(v,b)
    return overlap(u,v)


def check(mesh=32768):
    L,d,X,lam,mu,e=Q(8,13),Q(13,42),Q(1,98),Q(23,42),Q(33,29),Q(1,10**9)
    A=(Q(3,2)-d)/2; B=A+Q(1,2); c=(3-L)/2
    h=L-d; T=B-1; D=Q(1,2)-h
    v=min(D/2,(d-T)/2); H=h+v; K=(H-D)/2
    C0=L-X; C=C0+e
    # tau(s)=I-J*s. Each tuple stands for ax+by>=c.
    I=X*(lam+2*mu*c); J=2*mu*X; g=1-J; b0=T+I-J*B
    squ=[(1,0,0),(0,1,0),(-1,0,-1),(0,-1,-1),(-1,-1,-c)]
    old1=polygon(squ+[(1,0,Q(1,2)),(1,1,A),(-1,-1,-B)])
    old2=polygon(squ+[(1,0,Q(1,2)),(1,1,B+e),(J,J-1,I-Q(1,2))])
    old3=polygon(squ+[(-1,0,-Q(1,2)),(0,1,Q(1,2)),(1,1,B+e),(2-J,1-J,Q(3,2)+e-I)])
    old=sum(area(p) for p in (old1,old2,old3))
    shoulderEnd=b0+g*v; tip=L-H; mid=(h-D)/2
    pieces=[(0,2*b0,h,0),(2*b0,2*shoulderEnd,h-b0/g,1/(2*g)),
            (2*shoulderEnd,2*tip,H,0),(2*tip,Q(1,2),L,-Q(1,2))]
    cuts=sorted(x for x in {e,mid,K,L-Q(1,2),h,H} if e<=x<=H)
    total=0
    scale=10**19
    for start,end in zip(cuts,cuts[1:]):
        count=max(1,(mesh*(end-start)/H).__ceil__())
        width=(end-start)/count
        for i in range(count):
            l=start+width*i; r=l+width
            lo=max(0,b0+g*(r-h)) if l>=h else 0
            hi=min(Q(1,2),L-r)
            if r<=K:
                lowerE=b0+g*(D+2*l-h) if l>=mid else 0
                hi=min(hi,C0-r*(C0-lowerE)/(D+2*r))
            if hi<=lo: continue
            zero=0
            for u,w,q,s in pieces:
                # Score uses n=l, the worst point of the horizontal bin.
                zero+=positive_length(max(lo,u),min(hi,w),
                    (1+e)*s,-l/2+(1+e)*(q-s*C),C*(l-(1+e)*q))
            total+=((2*(hi-lo)+zero)*width*scale/4).__floor__()
    lower=old+Q(total,scale)
    print("Independent rational inner mass",lower,"=",float(lower))
    assert lower>Q("0.296266")
    return lower


if __name__=="__main__":
    check()
