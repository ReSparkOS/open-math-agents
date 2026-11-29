"""Independent exact physical-coordinate review of the two-perspective tile.

Requires Python 3.10+ and z3-solver. Run without -O. The optional --no-smt
mode verifies all areas and height constants with the standard library.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

EPS,ETA = F(1,10**6),F(1,60000)
C,K,R = F(9,16),F(7,50), F(22511,22500)
TAGS=((1,0),(0,1),(0,0),(0,0))


def old_slacks(x,y,kind):
    common=[x,1-x,y,1-y,F(5,4)-x-y]
    if kind==0:
        return common+[x-F(1,2),x+y-F(2,3),F(7,6)-x-y]
    if kind==1:
        return common+[x-F(1,2),F(1,2)-y,x+y-F(7,6)-EPS]
    return common+[F(1,2)-x,y-F(1,2),x+y-F(7,6)-EPS,2*x+y-F(3,2)-EPS]


def new_slacks(u,v,kind):
    a,b=1-u,1-v
    n=F(1,2)-a-b
    common=[u,1-u,v,1-v,n-ETA,F(1,3)-n]
    if kind in (0,1):
        return common
    if kind==2:
        return common+[a-F(1,100),n-F(1,3)+F(7,25)*a]
    return common+[a-F(9,50),F(121,400)-a,b,F(143,2000)-a/5-b,
        F(121,1000)-2*a/5-b,b-F(1,6)+F(18,25)*a]


def physical_slacks(x,y,i):
    if i<3:
        return old_slacks(x,y,i)
    u,v=TAGS[i-3]
    return new_slacks(2*x-u,2*y-v,i-3)


def affine_facets(i):
    """Recover the coefficients of every physical affine slack by evaluation."""
    o,x,y=(physical_slacks(*point,i) for point in [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))])
    return [(a-c,b-c,c) for a,b,c in zip(x,y,o)]


def slab_area(facets):
    # Collect x-coordinates where any pair of affine boundary lines meet.
    cuts={F(0),F(1)}
    for (a,b,c),(d,e,f) in combinations(facets,2):
        determinant=a*e-b*d
        if determinant:
            x=(b*f-e*c)/determinant
            if 0<x<1:
                cuts.add(x)
    total=F(0)
    ordered=sorted(cuts)
    for lo,hi in zip(ordered,ordered[1:]):
        x=(lo+hi)/2
        if any(a*x+c<=0 for a,b,c in facets if not b):
            continue
        lower=max((-(a*x+c)/b for a,b,c in facets if b>0),default=F(0))
        upper=min((-(a*x+c)/b for a,b,c in facets if b<0),default=F(1))
        total+=(hi-lo)*max(F(0),upper-lower)
    return total


def cross_test():
    import z3 as z
    def feasible(conditions):
        s=z.SolverFor('QF_NRA')
        s.add(*conditions)
        answer=s.check()
        if answer==z.unknown:
            raise RuntimeError(s.reason_unknown())
        return s.model() if answer==z.sat else None

    def positive(slacks):
        return [x>0 for x in slacks]

    x,y,u,v=z.Reals('x y u v')
    for i,j in combinations(range(7),2):
        assert feasible(positive(physical_slacks(x,y,i)+physical_slacks(x,y,j))) is None

    # The middle site can have any of the three tags and its double (u,v)
    # covers the whole open band; tags make no difference to this congruence.
    # For old+old, and for old+new, the ordinary sum is (u+h,v+k).
    oldold_checks=0
    for i,j in combinations(range(3),2):
        for h,k in product((0,1),repeat=2):
            assert feasible(positive(old_slacks(x,y,i)+old_slacks(u+h-x,v+k-y,j)+new_slacks(u,v,0))) is None
            oldold_checks+=1
    for i in range(3):
        for h,k in product((0,1),repeat=2):
            assert feasible(positive(old_slacks(x,y,i)+old_slacks(u+h-x,v+k-y,i)+new_slacks(u,v,0))) is None
            oldold_checks+=1

    # Now (x,y) is the new endpoint's physical base. Its actual endpoint is
    # ((x+i)/2,(y+j)/2). Reflect that endpoint about the proposed new middle.
    # For each of its two possible middle scores, ask for an actual row where
    # BOTH endpoint scores are too small. All denominators are strictly positive.
    def components(xx,yy):
        a,b=1-xx,1-yy
        n=F(1,2)-a-b
        return ((n,C-a),(K*n,F(1,50)+b))

    new_s=components(x,y)
    mid_s=components(u,v)
    checks=0
    for tag,(i,j) in enumerate(TAGS):
        for h,k,old in product((0,1),(0,1),range(3)):
            p,q=u+h-(x+i)/2,v+k-(y+j)/2
            row=positive(new_slacks(x,y,tag)+new_slacks(u,v,0)+old_slacks(p,q,old))
            for num,den in mid_s:
                counter=[qn*den<R*num*qd for qn,qd in new_s]
                model=feasible(row+counter)
                assert model is None,(tag,h,k,old,model)
                checks+=1

    # New+new: changing an endpoint bit would force an ordinary half-period
    # shift in that coordinate of the base midpoint. Test this in one
    # coordinate independent of the polygon or the three chosen tags.
    last=z.Real('last')
    for i,j,h in product((0,1),(0,1),(0,1)):
        common=[z.Q(1,2)+z.Q(1,60000)<t for t in [x,u,last]]+[t<1 for t in [x,u,last]]
        condition=(x+i)/2+(last+j)/2==u+h
        if i!=j:
            assert feasible(common+[condition]) is None
        else:
            assert feasible(common+[condition,x+last!=2*u]) is None
    print('Z3 version',z.get_version_string(),'old-old exclusions',oldold_checks,
          'mixed-score counterexamples excluded',checks)


def check_new_patch_margins():
    # For every 00 return, a_m<a_e/2 and n_m<1/3. Since
    # b_m=1/2-a_m-n_m, it follows that b_m>1/6-a_e/2.
    # Compare f2(endpoint) to both resulting middle-score bounds. The
    # two cross-multiplied differences decrease with b, so each is
    # smallest on one of the two upper edges of the added polygon.
    edges=[(F(9,50),F(99,400),F(143,2000),F(1,5)),
           (F(99,400),F(121,400),F(121,1000),F(2,5))]
    result=[]
    for lo,hi,intercept,slope in edges:
        def gaps(a):
            b=intercept-slope*a
            n=F(1,2)-a-b
            middle=R*(F(1,50)+b)/3
            return K*n*(C-a/2)-middle, n*(F(1,50)+F(1,6)-a/2)-middle
        for j in range(2):
            def gap(a):
                return gaps(F(a))[j]
            quadratic=(gap(1)+gap(-1))/2-gap(0)
            linear=(gap(1)-gap(-1))/2
            assert quadratic>0
            vertex=-linear/(2*quadratic)
            values=[gap(lo),gap(hi)]
            if lo<vertex<hi:
                values.append(gap(vertex))
            assert min(values)>0
            result.append(min(values))
    print('independent 00-patch polynomial margins',*[str(x) for x in result])

def main():
    opts=ArgumentParser(description=__doc__)
    opts.add_argument('--no-smt',action='store_true')
    args=opts.parse_args()
    areas=[slab_area(affine_facets(i)) for i in range(7)]
    assert sum(areas[:6])==F(11866853377853,40500000000000)
    theta=sum(areas)
    print('physical polygon areas',*[str(x) for x in areas])
    print('total',theta,'additional area',areas[-1],'above 7/24',theta-F(7,24))
    with localcontext() as ctx:
        ctx.prec=35
        print('base-2 coefficient',2*((Decimal(theta.denominator)/Decimal(theta.numerator)).ln()/Decimal(2).ln()).sqrt())
    # Every choice of two score prefactors has endpoint/middle ratio >=8/225.
    # Six terms of the binomial expansion suffice, even for this worst ratio.
    assert F(1,50)/C==F(8,225)
    ratio=F(8,225)*sum(comb(10000,j)*(R-1)**j for j in range(7))
    assert ratio>F(5,2)
    check_new_patch_margins()
    if not args.no_smt:
        cross_test()

if __name__=='__main__':
    assert __debug__
    main()
