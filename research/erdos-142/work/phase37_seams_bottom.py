"""Rational doubled base guaranteed empty after paying for the bottom strip of P0."""
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from phase37_seams import polys, lifted, zero, A, R, L, d, box, boxes_overlap
from torus_polygons import area, add, scale, hull, rect, cut, subtract, cross

def outer_sites():
    """Secant below each concave curved floor, so this is a geometric superset."""
    old=list(polys)+lifted
    for l,r,t,v,m,b,g,p in zero:
        ld=m*l+b-g/(l+p);rd=m*r+b-g/(r+p)
        q=cut(rect(l,r,0,1),[(-(rd-ld)/(r-l),1,ld-l*(rd-ld)/(r-l)),(t,-1,-v)])
        if q:old.append(q)
    return old

def uniform():
    from phase9_three_lift_certificate import interiors_overlap
    B=A+R/2
    tmax=F(1,50)
    region=cut(rect(F(1,2),B,0,2*tmax),[(-2,-1,-2*B)])
    shapes=outer_sites()
    tests=0
    for i,p in enumerate(shapes):
        for j in range(i,len(shapes)):
            both=add(p,shapes[j])
            for u,v in product((0,-1),repeat=2):
                if i==j==0 and v==0:continue
                assert not interiors_overlap(region,scale(both,1,(u,v))), (i,j,u,v)
                tests+=1
    # For the two skipped horizontal carries, the actual old heights satisfy
    # physical y_p>=t, y_q>=t and their unwrapped sum cannot be Y<2t.
    c=F(3,2)*(B-F(1,2))-(1-L)
    best_t=2*c/5
    assert 0<best_t<tmax<L-F(1,2)-d
    # Reflection certificate for minimality of this cut. On the triangular
    # prism 0 <= s <= tmax, 0 <= y <= s, L-y <= x <= 1, all pertinent
    # linear constraints reach their extrema among these endpoint choices.
    for s in (F(0),tmax):
        assert F(1,2)<=L-s and L-s<=B-s
        for y in (F(0),s):
            for x in (L-y,F(1)):
                xx,yy=1+L-s-x,2*s-y
                assert xx+x==1+L-s and yy+y==2*s
                assert s<=yy<=2*s and F(1,2)<xx<=1
                assert L<=xx+yy<=1+s<L+F(1,2)
                assert 2*xx+yy>=2*L-s>F(1,2)+L+d
    print('matching reflection cut lower bound checked on the full parameter range')
    print('uniform t range',0,tmax,'wrapped old pairs excluded',tests)
    print('three-tag geometric peak before mixed rows',float(c*c/5),'at t',float(best_t))

def gaps(t):
    old=outer_sites()
    old[0]=cut(old[0],[(0,1,t)])
    domain=rect(F(1,2),A+R/2,0,2*t)
    rem=[domain]
    for i,p in enumerate(old):
        for j in range(i,len(old)):
            z=add(p,old[j])
            for u,v in product((0,-1),repeat=2):
                poly=scale(z,1,(u,v))
                if not boxes_overlap(box(domain),box(poly)):continue
                prev=sum(map(area,rem),F(0))
                rem=[q1 for q in rem for q1 in subtract(q,poly)]
                after=sum(map(area,rem),F(0))
                if after<prev:print('active',i,j,u,v,'cut',float(prev-after))
    print('base-hole fraction of horizontal candidate',float(sum(map(area,rem),F(0))/area(domain)))
    print('physical three-tag room minus deletion',
          float(3*sum(map(area,rem),F(0))/4-(1-L)*t-t*t/2))
    for q in rem:
        print('polygon',[(float(x),float(y)) for x,y in q])
    return rem
if __name__=='__main__':
    uniform()
    for t in (F(1,2000),F(1,1000),F(1,500),F(1,200),F(1,100)):
        print('t',t)
        gaps(t)
