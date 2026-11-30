"""Exact real-arithmetic counterexample queries for the angular ridge repair.
Run with Python and z3-solver. All tests use real variables, including the trim.
"""
from fractions import Fraction as F
import z3

Q = z3.RealVal
L,H,h,delta = map(Q,("11/19","7/19","9/38","149981/1900000"))
e,am,bm,az,bz,px,py = z3.Reals("e am bm az bz px py")
nm,nz = L-am-bm,L-az-bz
dm,dz = L-am,L-az
D,G = nz-2*nm,2*bm-bz
start = L-Q("1/2")+2*e-delta
def minimum(a,b): return z3.If(a<=b,a,b)
def maximum(a,b): return z3.If(a>=b,a,b)
def roof(x): return minimum(L-x,minimum(H,maximum(h,h+x-start)))
def strip(a,b):
    n=L-a-b
    return z3.And(0<a,a<Q("1/2"),0<b,b<1,e<n,n<H,z3.Or(n<h,n-h+start<a))
lev=px+py
old=z3.And(0<px,px<1,0<py,py<1,lev<(3-L)/2,z3.Or(
    z3.And(px>Q("1/2"),L<lev,lev<L+Q("1/2"),delta<px-Q("1/2")+lev-L),
    z3.And(px>Q("1/2"),py<Q("1/2")-2*e,L+Q("1/2")+e<lev),
    z3.And(px<Q("1/2"),py>Q("1/2"),L+Q("1/2")+e<lev,Q("3/2")-e<2*px+py)))
base=[0<e,e<=Q("1/100000000"),strip(am,bm),strip(az,bz),old]
count=0
def check(name, assumptions, conclusion):
    global count
    solver=z3.SolverFor("QF_NRA")
    solver.add(*assumptions,z3.Not(conclusion))
    result=solver.check()
    if result!=z3.unsat:
        raise ValueError((name,result,solver.model() if result==z3.sat else solver.reason_unknown()))
    count+=1

for i,j in ((1,0),(0,1),(0,0)):
    # 2p+(1-a_z+i,1-b_z+j)-2(1-a_m,1-b_m) is even in both coordinates.
    # Unit coordinates bound each half-expression strictly between -1 and 2.
    rx,ry=2*px-1+i+2*am-az,2*py-1+j+2*bm-bz
    check("carry range",base,z3.And(-2<rx,rx<4,-2<ry,ry<4))
    rows=base+[z3.Or(rx==0,rx==2),z3.Or(ry==0,ry==2)]
    if i+j:
        check("odd separation",rows,z3.And(D>0,z3.Or(
            z3.And(D<=2,G>=0,G<=2),nz*dm-nm*dz>=Q("1/1000"))))
        check("old partner recovered",rows,z3.And(rx==2*px-1+i+L+D-G,ry==2*py-1+j+G))
    else:
        R=roof(az/2)
        check("zero midpoint envelope",rows,z3.And(2*am<az,nm*(L-az/2)<=R*dm))
        patch=(1+2*e)*R*dz<nz*(L-e-az/2)
        check("zero endpoint floor",rows+[patch],z3.And(nz*(L-az/2)>R*dz,3*nz>dz))
check("uniform denominators",base,z3.And(13*dm>1,13*dz>1,dm<1,dz<1))
# The angular transform is convex, by the defining positive square roots.
x,y,u,X,Y,Z=z3.Reals("x y u X Y Z")
check("weighted angular Jensen",[0<=u,u<=1,0<=X,0<=Y,0<=Z,X*X==1-x,Y*Y==1-y,
      Z*Z==1-(u*x+(1-u)*y)],1-Z<=u*(1-X)+(1-u)*(1-Y))
# Cap normalizations and gain margins at the smallest parameter.
m=1000; k=m**3
assert F(13*m,k)<F(1,100)
assert (1-F(9,100))**2 < 1-F(1,16)
assert F(k,2000)-13*m>6 and 25*m-13*m>6
assert 1+6+6**2/2+6**3/6+6**4/24 > 65
print(f"PASS: {count} counterexample queries UNSAT; rational gain margins verified.")
