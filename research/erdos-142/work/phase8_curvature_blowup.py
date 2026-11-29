"""Exact symbolic checks for the two-row common-curvature barrier. Python 3."""
from fractions import Fraction as F


def high_side(right,p,t):
    x,y=p
    walls=[x,1-x,y,1-y,x+y-F(7,6)-t,F(17,12)-x-y]
    return walls+([x-F(1,2),F(1,2)-y] if right else [F(1,2)-x,y-F(1,2),2*x+y-F(3,2)-t])


def midpoint(p,q): return tuple((x+y)/2 for x,y in zip(p,q))


def configs(t):
    x=(F(1),F(1,6)+t); y=(F(2,3)+t,F(1,2))
    z=tuple(2*b-a for a,b in zip(x,y))
    w=(F(1,3)-t,F(5,6)+3*t); m=midpoint(y,w)
    return x,y,z,w,m


def fold(p): return (p[0]+F(1,2),p[1]-F(1,2))


def check_boundary_rows(t):
    x,y,z,w,m=configs(t)
    assert y==midpoint(x,z)
    for p,right in ((x,1),(y,1),(z,0),(w,0),(m,0)):
        assert min(high_side(right,p,t))>=0
    # Both sides of the torsion identity exist on an open neighborhood.
    left=(F(5,12),F(11,12))
    assert min(high_side(0,left,t)+high_side(1,fold(left),t))>0
    # Each boundary triple is approachable by a strict triple, by convexity.
    for a,b,ymid in [((98,24),(47,73),1),((70,49),(29,95),0)]:
        a,b=[tuple(F(v,100) for v in p) for p in (a,b)]
        assert min(high_side(1,a,t)+high_side(ymid,midpoint(a,b),t)+high_side(0,b,t))>0


def check_matrix(t):
    x,y,z,w,m=configs(t)
    terms=[(1,x),(1,fold(z)),(-1,y),(1,fold(w)),(-2,fold(m))]
    assert sum(n for n,p in terms)==0
    assert all(sum(n*p[i] for n,p in terms)==0 for i in (0,1))
    aa,ab,bb=[sum(n*p[i]*p[j] for n,p in terms) for i,j in [(0,0),(0,1),(1,1)]]
    ss,sd,dd=(aa+2*ab+bb)/2,(aa-bb)/2,(aa-2*ab+bb)/2
    assert (ss,sd,dd)==(t*t/4,-t/6-5*t*t/4,-F(1,9)+t+41*t*t/4)
    cost=sum((a-c)**2+(b-e)**2 for a,b,c,e in zip(x,y,z,w))
    assert cost==F(10,9)-2*t+21*t*t
    # Substituting Q=A*11^T+6*diag(1,0) gives this lower bound on A*t^2.
    assert 2*(cost-6*aa)==F(26,9)-8*t-6*t*t
    return ss,sd,dd,cost


def check():
    T=F(1,60)
    # All geometric slacks are affine in t. The moment matrix is quadratic.
    for t in [F(0),T]: check_boundary_rows(t)
    for t in [F(0),T/2,T]: check_matrix(t)
    assert -F(1,9)+T+41*T*T/4<0
    a,b,d,cost=check_matrix(T)
    bound=(cost-2*(a+d))/7202
    assert bound>a and (bound-a)*(bound-d)>b*b
    # lim det(K)/t²=-1/18, the other eigenvalue tends to -1/9.
    det_limit=-F(1,9)*F(1,4)-F(1,6)**2
    eigen_limit=det_limit/(-F(1,9))
    curvature_limit=(F(10,9)+F(2,9))/eigen_limit
    assert eigen_limit==F(1,2) and curvature_limit==F(8,3)
    # Right-polygon incircle center and strip inradius squared.
    for t in [F(0),T]:
        o=(F(107,120)+t/2,F(2,5)); r2=(F(1,4)-t)**2/8
        assert sum(o)-(F(7,6)+t)==F(17,12)-sum(o)
        margins=[o[0]-F(1,2),1-o[0],o[1],F(1,2)-o[1]]
        assert min(margins)>=F(1,10)
    assert F(1,128)<F(1,10)**2 and curvature_limit/128==F(1,48)
    print('liminf delta^2 lambda_max(Q-2I) >=',curvature_limit)
    print('liminf delta^2 osc(h) >=',curvature_limit/128)
    print('at delta=1/60, lambda_max(Q-2I) > 7202')


if __name__=='__main__': check()
