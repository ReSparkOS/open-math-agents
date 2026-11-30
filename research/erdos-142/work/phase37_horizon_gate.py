"""Exact polygon underfills for the curved guard on the third lift."""
from fractions import Fraction as F
from phase37_horizon_check import c,t,pole,rho
from phase37_tilted_retune import geometry,bracket,ETA
from torus_polygons import rect,cut,scale,area
from phase19_shifted_area import axis_strips

b=F(62995820000019,76000000000000)
l=2*b-1
k=(2*b-t+2*c*t)/(2+t)
s=1+2*(2*b-k-F(41,38))
assert s==F(4043129980003591,6441000000000000)
theta0=F('0.2962808230370959')
roi,old=geometry(b,c,t,slanted=True,kappa=F(741,1000))

def cells(count):
    cuts=[F(1,2)+(l-F(1,2))*i/count for i in range(count+1)]
    fresh=[]
    for a,r in zip(cuts,cuts[1:]):
        q=rho*(r-pole)/((1+r)/2-pole)
        # For X in (a,r), q upper bounds the increasing denominator ratio.
        p=cut(roi,[(1,0,a),(-1,0,-r),(1,1,s),(q,1,q*l)])
        if p: fresh.append((p,q,r))
    far=cut(roi,[(1,0,l),(1,1,s)])
    if far:fresh.append((far,None,None))
    return fresh

def result(n):
    fresh=cells(n)
    extra=(2*area(roi)+sum(area(p) for p,_,_ in fresh))/4
    loss=(t+F(1,10**17))*(1-c)**2/2
    floor,coefficient=bracket(theta0+extra-loss)
    print(n,'area',floor,'coefficient',coefficient,'added third-tag area',float((sum(area(p) for p,_,_ in fresh)-area(old[2]))/4),flush=True)
    return floor,coefficient

if __name__=='__main__':
    for n in (1,2,4,8,16,32):result(n)

