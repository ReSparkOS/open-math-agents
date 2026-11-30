"""Original concave positive-slope slant only. Zero trims, no cap or extra scores."""

from fractions import Fraction as Q
from math import isqrt
from phase23_clipped_pole import integrated_corner
from phase23_slant_parameter_certificate import logrange

L,d,xi=Q(8,13),Q(13,42),Q(1,98)
C=L-xi
M=C-Q(1,2)
h=L-d
T,D=Q(1,4)-d/2,Q(1,2)-h
H=h+D/2
K=(H-D)/2
A,c=Q(3,4)-d/2,(3-L)/2
half=Q(1,2)
old=(Q(1,4)-(A-half)**2)/2+(c-1)/2
unit=10**21


def curve(r): return xi*(M+r)/(2*M+r)
def derivative(r): return xi*M/(2*M+r)**2


def profiles(m):
    r=[D*i/m for i in range(m+1)]
    chords=[]
    tangents=[]
    for x in r:
        g=derivative(x)
        tangents.append((curve(x)-g*x,g))
    for x,y in zip(r,r[1:]):
        g=(curve(y)-curve(x))/(y-x)
        chords.append((x,y,curve(x)-g*x,g))
    cuts=[Q(0)]+[(v-u)/(a-b) for (u,a),(v,b) in zip(tangents,tangents[1:])]+[D]
    assert all(x<y for x,y in zip(cuts,cuts[1:]))
    return chords,[(x,y,b,g) for x,y,(b,g) in zip(cuts,cuts[1:],tangents)]


def integrals(lines):
    # r=D-2(z-h); E(z)=T+z-h+curve(r).
    slopes=[(h+(D-y)/2,h+(D-x)/2,T+b+D*g-(1-2*g)*h,1-2*g)
            for x,y,b,g in reversed(lines)]
    first=slopes[0][2]+slopes[0][3]*h
    last=slopes[-1][2]+slopes[-1][3]*H
    assert first>0 and last<L-H<half
    roof=[(Q(0),first,h,Q(0))]
    for l,r,b,g in slopes:
        assert g>0 and roof[-1][1]==b+g*l
        roof.append((b+g*l,b+g*r,-b/g,1/g))
    roof.extend([(last,L-H,H,Q(0)),(L-H,half,L,Q(-1))])
    mass=low=high=0
    for l,r,b,g in roof:
        mass+=((r-l)*(b+g*(l+r)/2)*unit).__floor__()
        p,q=2*l,min(2*r,half)
        if q<=p: continue
        m=g/2
        poly=(q-p)*(2*(b+m*C)+m*(p+q))
        scale=2*C*(b+2*m*C)
        lo,hi=logrange((C-p/2)/(C-q/2))
        low+=((poly-max(scale*lo,scale*hi))*unit).__floor__()
        high+=((poly-min(scale*lo,scale*hi))*unit).__ceil__()
    mid=(h-D)/2
    lo,hi=integrated_corner(Q(0),mid,Q(0),Q(0))
    cutlo=(lo*unit).__floor__()
    cuthi=(hi*unit).__ceil__()
    for l,r,b,g in slopes:
        l,r=(l-D)/2,(r-D)/2
        assert mid<=l<r<=K
        lo,hi=integrated_corner(l,r,b+D*g,2*g)
        cutlo+=(lo*unit).__floor__()
        cuthi+=(hi*unit).__ceil__()
    return [Q(x,unit) for x in (mass,mass+len(roof),low,high,cutlo,cuthi)]


def bounds(n=128):
    below,above=map(integrals,profiles(n))
    # A lower wall E gives an upper roof R and a larger low-corner charge.
    lo=old+(3*above[0]-below[3]-2*below[5])/4
    hi=old+(3*below[1]-above[2]-2*above[4])/4
    assert lo<=hi
    U=10**12
    a,b=(lo*U).__floor__(),(hi*U).__ceil__()
    lo,hi=Q(a,U),Q(b,U)
    log2l,log2h=logrange(Q(2))
    c_lo=isqrt((U**2*4*logrange(1/hi)[0]/log2h).__floor__())
    c_hi=isqrt((U**2*4*logrange(1/lo)[1]/log2l).__floor__())+1
    return a,b,c_lo,c_hi


if __name__=="__main__":
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 128
    print("chords:",n,"tangents:",n+1,"area and coefficient (units 10^-12):",*bounds(n))
