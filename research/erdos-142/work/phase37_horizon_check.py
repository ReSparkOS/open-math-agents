"""Replay both ridge layers and an independent quadratic check on the final perspective.

The direct test covers every candidate old polygon and every new endpoint tag.
It uses the attained rho=10009/10000 and k=10000; Bernoulli gives a factor >2.
"""
from fractions import Fraction as F
from phase36_joint_ridge import data,check,E
from phase37_rising_six_check import evaluate
from phase37_rising_perspective_referee import verify
from phase37_tilted_retune import geometry
from torus_polygons import rect,cut,scale

L,d,h,D=F(11,19),F(149981,1900000),F(7481,190000),F(21,380)
c,t,g,pole=F(191,300),F(13,50),F(741,1000),F(17,100)
rho=F(10009,10000)
k=10000

def verify_all():
    result=evaluate(L,d,h,D,c,t,g,pole,k)
    assert result==(F('0.2988548604726070'),F('2.6400629450354889'))
    old,_,zero,A,R,corner,_=data(L,d,h,D)
    b=A+R/2
    assert b==F(62995820000019,76000000000000)
    old=old+[scale(corner,F(1,2),(F(i,2),F(j,2))) for i,j in ((0,0),(0,1),(1,0))]
    for l,r,M,B,m,v,z,p in zero:
        f=lambda x: m*x+v-z/(x+p)
        line=(f(r)-f(l))/(r-l)
        q=cut(rect(l,r,0,1),[(-line,1,f(l)-line*l),(M,-1,-B)])
        if q: old.append(q)
    old=[cut(q,[(-t,1,-t*c)]) for q in old]
    roi,endpoints=geometry(b,c,t,slanted=True,kappa=g)
    result2=verify(roi,endpoints,old,pole,rho)
    print('direct final score ratio test:',result2,'rho',rho)
    assert result2==(True,27)
    assert (1+k*(rho-1))*(F(1,2)-pole)/(b-pole)>2
    print('all 27 full nonlinear mixed cases UNSAT; resulting powered rank gain exceeds 2')

if __name__=='__main__':verify_all()
