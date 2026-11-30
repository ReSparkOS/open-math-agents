"""Area and modular witnesses for the two optional regions charged to old deletions."""
from fractions import Fraction as F
from torus_polygons import area, rect, restrict

def region(c, h, eta, eps):
    L=3-2*c
    D=2*c-F(7,3)
    # This is the 00 region. The 11 region interchanges a and b.
    def slacks(a,b):
        n=L-a-b
        return a,b,n-eta,h-n,a-n,h-n-a,D-2*eps-(a-n),F(1,3)-(a-b)
    poly=rect(0,L,0,L)
    for k in range(8):
        poly=restrict(poly,lambda v:slacks(*v)[k])
    return poly

def physical(a,b,i,j):
    return (1-a+i)/2,(1-b+j)/2

def check(c,h,eta,eps):
    L=3-2*c
    D=2*c-F(7,3)
    poly=region(c,h,eta,eps)
    assert area(poly)>0
    a=sum(x for x,y in poly)/len(poly)
    b=sum(y for x,y in poly)/len(poly)
    n=L-a-b
    lam=min(a,b,a-n,n+a-eta)/10
    for tag in (0,1):
        aq,bq=(a,b) if tag==0 else (b,a)
        A,B=(lam,bq) if tag==0 else (aq,lam)
        level=L-A-B
        assert eta<level<h and 0<level-2*n<D-2*eps
        q=physical(aq,bq,tag,tag)
        r=physical(A,B,1,0)
        q10=physical(aq,bq,1,0)
        old_low=((F(1,2)+aq/2-lam,F(1,2)-bq/2) if tag==0 else
                 (1-aq/2,bq/2-lam))
        old_up=((1-aq+lam/2,F(1,2)-bq/2) if tag==0 else
                (1-aq/2,F(1,2)-bq+lam/2))
        assert all(0<x<1 for p in (old_low,old_up) for x in p)
        assert old_low[0]>F(1,2) and F(2,3)<sum(old_low)<F(7,6)
        assert old_up[0]>F(1,2)>old_up[1] and F(7,6)+eps<sum(old_up)<c
        assert all((x+y-2*z)%1==0 for x,y,z in zip(old_low,q,r))
        assert all((x+y-2*z)%1==0 for x,y,z in zip(old_up,r,q10))
    print("cut",c,"optional area per tag in charged region",area(poly)/4,
          "both tags",area(poly)/2)
if __name__=="__main__":
    for c,h in [(F(5,4),F(1,3)),(F(31,24),F(1,4))]:
        check(c,h,0,0)
        check(c,h,F(1,60000),F(1,10**6))

