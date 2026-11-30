"""Exact old-polygon range for the quarter-edge family.

The positive check holds for every real d, e>0 and h>=-e. In the open
nondegenerate range 0<e<d<1/2 the last query constructs an actual forbidden
row for every h<-e. The parameter h denotes the base strip height.
"""
from fractions import Fraction as Q
from itertools import product
from phase19_old_level_rows import z3


d,h,e = z3.Reals("d h e")
A,B,c=Q(3,4)-d/2,Q(5,4)-d/2,(3-d-h)/2
half=Q(1,2)


def old(p):
    x,y=p
    s=x+y
    return z3.And(x>0,x<1,y>0,y<1,s<c,z3.Or(
        z3.And(x>half,s>A,s<B),
        z3.And(x>half,y<half,s>B+e),
        z3.And(x<half,y>half,s>B+e,2*x+y>Q(3,2)+e)))


def verify(name,*conditions):
    solver=z3.Solver()
    solver.add(*conditions)
    status=solver.check()
    assert status==z3.unsat,(name,status,solver.model() if status==z3.sat else "")


def minimum(x,y): return z3.If(x<=y,x,y)
def maximum(x,y): return z3.If(x>=y,x,y)


def check():
    x,y,z=(z3.Reals(k+"1 "+k+"2") for k in "xyz")
    i,j=z3.Ints("i j")
    ordinary=[e>0,h>=-e,old(x),old(y),old(z),x[0]+z[0]==2*y[0]+i,
              x[1]+z[1]==2*y[1]+j]
    verify("negative total carry",*ordinary,i+j<0)
    for a,b,f,k in product((0,half),(0,half),(0,half),(-1,0,1)):
        tags=[p[0]>half if s else p[0]<half for p,s in zip((x,y,z),(a,b,f))]
        residual=2*k*y[0]+Q(k*k,2)-2*a*x[0]-2*f*z[0]+4*b*y[0]+a*a+f*f-2*b*b
        verify("folded residual",*ordinary,*tags,i==k,j==-k,
               sum(x)-sum(z)<e,sum(z)-sum(x)<e,residual<0)
    print("All 25 counterexample queries UNSAT for every real d, e>0, h>=-e.")

    # In the converse, w is the sum of the two endpoints' first coordinates.
    w=(1+maximum(2-B,1-d+e))/2
    boundary=(A+B+e+1)/2
    step=minimum(minimum(c-boundary,(w-(1-d+e))/2),minimum((d-e)/4,(half-e)/4))/2
    s,t=A+step,B+e+step
    upper_x=(maximum(maximum(t-1,Q(3,2)+e-t),w-s)+minimum(half,w-half))/2
    lower_x=w-upper_x
    x=(lower_x,s-lower_x)
    z=(upper_x,t-upper_x)
    y=((1+w)/2,(s+t-w)/2)
    verify("negative-carry witness",e>0,e<d,d<half,h< -e,z3.Not(z3.And(
           old(x),old(y),old(z),x[0]+z[0]==2*y[0]-1,x[1]+z[1]==2*y[1],
           sum(x)+sum(z)<2*sum(y))))
    print("Exact converse for every 0<e<d<1/2 and h<-e: the explicit old row has carry (-1,0).")


if __name__=="__main__":
    check()
