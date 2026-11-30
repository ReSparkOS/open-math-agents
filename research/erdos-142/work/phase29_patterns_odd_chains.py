"""Integer/rational area and symbolic midpoint-dual checks for horizontal odd chains."""
from fractions import Fraction as F

EPS=F(1,10**9)
UNIT=10**20
LIMIT=1_000_001


def certified_area(last):
    """Round down each positive rational contribution before summing it."""
    assert last>=5 and last%2
    d=EPS.denominator
    total=0
    for m in range(5,last+1,2):
        # Annular width 2/[m(m+2)]. Vertical width 1/8-1/(2m)-ε/2.
        # Remove up to 3ε/2 at each of the (m+1)/2 partners.
        num=d*(m-4)-4*m-6*m*(m+1)
        den=4*m*m*(m+2)*d
        assert num>0
        total+=UNIT*num//den
    return F(total,UNIT)


def one_dual(k):
    m=2*k+1
    coeff=[0]*(k+2)
    paths=[(i-1,i,i+1) for i in range(1,k+1)]+[(k,0,k+1),(0,k+1,1)]
    cost=0
    for l,j,r in paths:
        assert (l+r-2*j)%m==0 and l!=r
        coeff[l]+=1;coeff[r]+=1;coeff[j]-=2
        cost+=(l-r)**2
    assert not any(coeff) and F(cost,m*m)==F(2,m)


def verify_geometry():
    """Check the common rational half-plane implication for all odd periods."""
    try:
        import z3
    except ImportError:
        from pathlib import Path
        import sys
        sys.path.insert(0,str(Path(__file__).parent/'board-0086-review/lib'))
        import z3
    rho,u,rho_m,xp=z3.Reals('rho u reciprocal_period upper_partner')
    h=F(1,4); L=F(7,12); C=L-EPS
    qx,qy=F(1,2)-rho,F(1,3)+u
    a,n=2*rho,h+2*(u-rho)
    sup=lambda z:z3.If(z<h,h,z)
    def roof(x):
        shoulder=sup(h+x-(F(1,12)+2*EPS-F(3,67)))
        return z3.If(L-x<z3.If(shoulder<F(3,8),shoulder,F(3,8)),L-x,
                     z3.If(shoulder<F(3,8),shoulder,F(3,8)))
    domain=[0<rho_m,rho_m<=F(1,5),rho>0,rho<rho_m,
            rho-F(1,8)+EPS/2<u,u<rho-rho_m/2]
    sat= z3.SolverFor('QF_NRA')
    sat.add(*domain,z3.Not(z3.And(0<qx,qx<F(1,2),0<qy,qy<F(1,2),
         a>0,a<F(1,2),EPS<n,n<roof(a),a+n<L,
         n*(C-a/2)<(1+EPS)*roof(a/2)*(C-a))))
    assert sat.check()==z3.unsat
    # Upper partners range only from q+xstep through the translated top.
    s=xp+qy
    old_low=z3.And(xp>F(1,2),L<s,s<F(13,12),F(3,67)<xp-F(1,2)+s-L)
    old_right=z3.And(xp>F(1,2),qy<F(1,2)-2*EPS,s>F(13,12)+EPS)
    ao,no=2-2*xp,2*s-F(29,12)
    odd=z3.And(F(3,4)<xp,xp<1,EPS<no,no<h,0<ao,ao<F(1,2),ao+no<L)
    no_holes=z3.And(z3.Or(s<F(13,12),s>F(13,12)+EPS),z3.Or(s<F(29,24),s>F(29,24)+EPS/2))
    sat=z3.SolverFor('QF_NRA')
    sat.add(*domain,xp>F(1,2),xp<1,xp<=1-rho+rho_m/2,no_holes,
            z3.Not(z3.Or(z3.And(s<F(29,24),z3.Or(old_low,old_right)),odd)))
    assert sat.check()==z3.unsat


def main():
    verify_geometry()
    for k in [2,3,4,5,11,17,50,100,250,1000]:
        one_dual(k)
    print('Symbolic base exclusion and coverage of every permitted partner: both UNSAT.')
    print('Unit-weight physical endpoint checks passed for 10 odd denominators; general telescoping proof in note.')
    for m in [51,501,LIMIT]:
        v=certified_area(m)
        print('Last denominator',m,'area lower numerator',int(v*UNIT),'over',UNIT)
    v=certified_area(LIMIT)
    assert v>F('0.0137051')
    earlier3=F(240624969100000603,964800000000000000000)
    earlier5=F(89918748191,16080000000000)
    assert earlier3+earlier5<F('0.00585') and v-earlier3-earlier5>F('0.00785')
    print('The physical forbidden area exceeds 0.0137051, or 0.00785 after subtracting both previously measured regions.')


if __name__=='__main__':
    main()
