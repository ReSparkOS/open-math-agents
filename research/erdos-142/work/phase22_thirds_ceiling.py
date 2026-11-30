"""Exact auxiliary checks for the sharp hierarchical three-fifths ceiling."""
from fractions import Fraction as Q
from phase19_old_level_rows import z3


L=Q(3,5)
H=Q(2,5)
half=Q(1,2)
eta,kappa,a,n,s,x,y,m=z3.Reals("eta kappa a n s x y m")
V=z3.If(s<=Q(1,10),Q(3,10),Q(1,5)+s)
cases=[]

def prove(name,premises,conclusion):
    solver=z3.Solver()
    solver.add(*premises,z3.Not(conclusion))
    outcome=solver.check()
    assert outcome==z3.unsat,(name,outcome,solver.model() if outcome==z3.sat else "")
    cases.append(name)

def R(u):
    return z3.If(u<=Q(1,10),Q(3,10),Q(1,5)+u)

common=[0<a,a<half,0<n,n<H,n<L-a,s==z3.If(a/2<Q(1,5),a/2,Q(1,5))]

# First return: the limiting p_1 may hit 1/2. Moving x just below s makes it strict.
px=half-s+a/2
py=half-(L-s-V)+(L-a-n)/2
prove("zero to top",common,z3.And(half<=px,px<1,0<py,py<1,
                                  Q(3,5)<px+py,px+py<Q(11,10)))

# At m/2 the ordinary old level is precisely c. A small downward
# perturbation of the middle level moves the partner into the open band.
px=1-y+x/2
py=half-(L-y-m/2)+(L-x-m)/2
prove("odd right-upper partner",
      [x>0,x<half,m>0,x+m<=L,x/2<y,y<(L+x)/2,y<half],
      z3.And(half<px,px<1,0<py,py<half,px+py==Q(6,5),y+m/2<L))

prove("first right abscissa",common+[a<Q(2,5)],z3.And((L+s)/2>a,(L+s)/2<=Q(2,5)))
prove("second right abscissa",common+[a>Q(2,5)],z3.And(s==Q(1,5),(L+s)/2==Q(2,5),
                                                       (L+(L+s)/2)/2==half,V/4==Q(1,10)))

# If n is below the limiting ray at a, every dyadic level V*w<n
# has an untruncated right endpoint strictly to the right of a.
w=z3.Real("w")
prove("bottom descendant reaches a",
      common+[0<w,w<1,V*w<n,n*(L-s)<V*(L-a)], L-(L-s)*w>a)

prove("clipped upper chord",
      [0<=kappa,kappa<=Q(1,20),a>Q(2,5),a<half-kappa],
      (L-a-kappa)*(Q(3,10)-kappa)<=H*(Q(3,10)-kappa)-Q(3,10)*(a-Q(1,5)))
prove("odd cap pays for uncertain zero strip",
      [0<=eta,eta<=Q(1,20),0<=kappa,kappa<=Q(1,20)],
      eta/8+kappa/40<=eta/4+kappa*(Q(1,10)-eta)/2)

# A small convex rectangle cut by the b>0 half-plane stays inside the
# nonconvex shoulder footprint, wherever its left support point lies.
sigma=z3.Real("sigma")
prove("convex subdomain remains on both odd sheets",
      [0<sigma,sigma<Q(1,5),x>sigma,x<half,0<m,m<R(sigma),x+m<L],
      z3.And(m<H,z3.Or(m<Q(3,10),m<Q(1,5)+x)))

print("All",len(cases),"exact real-algebra checks passed:",", ".join(cases))
