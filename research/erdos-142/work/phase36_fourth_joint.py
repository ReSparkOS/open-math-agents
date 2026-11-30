"""Certified fourth-sheet layer at the joint three-sheet parameters."""
from fractions import Fraction as F
from math import isqrt
from phase30_ridge_polygon_referee import log_bounds
import phase36_joint_ridge as joint
import phase36_fourth_certificate as arch

L,delta,h,D=F(29,50),F(13,280),F(1,578),F(5,846)
p,base,zero,A,R,original_three,lower=joint.data(L,delta,h,D)
arch.old.D=arch.D=D
arch.old.cap=arch.CAP=R
arch.old.A=A
arch.LAM=F(269,500)
arch.GAMMA=(2*arch.LAM+1)/4
arch.T=arch.LAM*D+(1-arch.LAM)*R/4
three,c=jwhere=joint.check(L,delta,h,D,'exact')
arch.fourth_checks((base,zero))
main,extra=arch.polygons()
assert arch.area(main)==joint.area(original_three)
extra_area=arch.area(extra)/4
total=three+extra_area
scale=10**16
target=F((total*scale).__floor__(),scale)
coeff=F(isqrt((4*scale**2*log_bounds(1/target)[1]/log_bounds(F(2))[0]).__floor__())+1,scale)
print('same three-sheet certified floor',three,float(three))
print('hinge lambda',arch.LAM,'T',arch.T,'gamma',arch.MARGIN)
print('11 polygon',[(str(x),str(y)) for x,y in extra])
print('fourth physical area',extra_area,float(extra_area))
print('certified floor',target,format(float(target),'.16f'),'coefficient upper',coeff,format(float(coeff),'.15f'))
assert target>F('0.29713994486455') and coeff<F('2.64634506')
