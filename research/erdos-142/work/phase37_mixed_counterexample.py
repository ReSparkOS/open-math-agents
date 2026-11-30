"""Strict rational separating axes for a genuine subrectangle of the lost zero sheet."""
from fractions import Fraction as F
from itertools import combinations, product

L,delta,e=F(153,265),F(35,702),F(1,10**12)
D=F(9,848)
half=F(1,2)
T,H=L-half,(3*L-1)/2
h,start,C=3*L-3*half,T+2*e-delta,L-e
dlo,dhi=F(1,2000),F(1,100)
ulo,uhi=e/4,e/2

def vertices(walls):
    points=set()
    for (a,b,c),(u,v,w) in combinations(walls,2):
        det=a*v-b*u
        if det:
            x,y=F(c*v-b*w,det),F(a*w-c*u,det)
            if all(A*x+B*y>=C for A,B,C in walls):
                points.add((x,y))
    assert len(points)>=3
    return points

def box(xlo,xhi,ylo,yhi):
    return list(product((xlo,xhi),(ylo,yhi)))

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(points):
    points=sorted(set(points))
    def chain(xs):
        h=[]
        for p in xs:
            while len(h)>1 and cross(h[-2],h[-1],p)<=0:
                h.pop()
            h.append(p)
        return h
    return chain(points)[:-1]+chain(reversed(points))[:-1]

def strict_gap(a,b):
    for body in (a,b):
        for x,y in zip(body,body[1:]+body[:1]):
            nx,ny=y[1]-x[1],x[0]-y[0]
            A=[nx*p+ny*q for p,q in a]
            B=[nx*p+ny*q for p,q in b]
            if max(A)<min(B) or max(B)<min(A):
                return True
    return False

def main():
    assert 0<dlo<dhi<D and 0<ulo<uhi<e
    for d in (dlo,dhi):
        a=1-L-2*d
        assert 0<a<half and L-a<=H and L-a<=h+a-start
        assert H<=L-a/2 and H<=h+a/2-start
        assert 0<L+2*d<1 and 0<1-2*uhi<1-2*ulo<1
    def width(d):
        return T+d-(1+e)*H*(T+d-e/2)/(H+d-e)
    assert H>T+e/2 and 1-(1+e)*H*(H-T-e/2)/(H+dlo-e)**2>0
    assert width(dlo)>uhi
    assert e<2*T+2*dlo-2*uhi<2*T+2*dhi<min(h,H)
    # The double of the test rectangle lies in the unit square.
    doubled=box(L+2*dlo,L+2*dhi,1-2*uhi,1-2*ulo)
    assert all(0<x<1 and 0<y<1 for x,y in doubled)
    common=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-(3-L)/2)]
    old=[vertices(common+ws) for ws in (
        [(1,0,half),(1,1,L),(-1,-1,-L-half),(2,1,half+L+delta)],
        [(1,0,half),(0,-1,2*e-half),(1,1,L+half+e)],
        [(-1,0,-half),(0,1,half),(1,1,L+half+e),(2,1,3*half-e)])]
    odd=[box(F(3,4),1,0,half),box(F(1,4),half,half,1)]
    checked=0
    for P,O in product(old,odd):
        S=hull((x+X,y+Y) for x,y in P for X,Y in O)
        for i,j in product((0,1),repeat=2):
            assert strict_gap(S,hull((x+i,y+j) for x,y in doubled))
            checked+=1
    print('strict rational separating axes',checked,'of 24')
    print('area of open zero-sheet subrectangle',(dhi-dlo)*(uhi-ulo))
    print('all three original polygon types and both complete one-bit bounding boxes excluded')

if __name__=='__main__':
    main()
