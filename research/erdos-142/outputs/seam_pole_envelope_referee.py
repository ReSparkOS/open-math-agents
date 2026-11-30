"""Bound the optimal third-sheet area of the finite activated-pole method.

Uses rational secants and tangents, exact integration of affine polygons, and
outward rational logarithm bounds. Python standard library only.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import re

b=F(62995820000019,76000000000000)
l=2*b-1
s=F(4043129980003591,6441000000000000)
slope=F(13,50)
roofs=[(-2,2*b),(slope,slope*(1-2*F(191,300)))]
floor=[(0,F(1,10**8))]
inner=F("0.2962808230370959")-F(34322888888888890209,2000000000000000000000)

def physical_area(left,right,floors):
    cuts={left,right}
    for (m,h),(n,j) in combinations(roofs+floors,2):
        if m!=n and left<(x:=F(j-h,m-n))<right:
            cuts.add(x)
    def height(x):
        return max(0,min(m*x+h for m,h in roofs)-max(m*x+h for m,h in floors))
    ordered=sorted(cuts)
    return sum((v-u)*(height(u)+height(v))/8 for u,v in zip(ordered,ordered[1:]))

def envelope(x):
    return (l-x)*(3*x-1)/(2*x)

def bracket(n):
    # The second derivative of the envelope is -l/x^3 throughout this interval.
    floors=floor+[(-1,s)]
    lo=hi=physical_area(l,b,floors)
    xs=[F(1,2)+(l-F(1,2))*i/n for i in range(n+1)]
    for a,r in zip(xs,xs[1:]):
        v=(a+r)/2
        grad=-F(3,2)+l/(2*v*v)
        sec=(envelope(r)-envelope(a))/(r-a)
        lo+=physical_area(a,r,floors+[(grad,envelope(v)-grad*v)])
        hi+=physical_area(a,r,floors+[(sec,envelope(a)-sec*a)])
    return lo,hi

def log_bounds(x):
    q=(x-1)/(x+1)
    assert 0<q<1
    lo=2*sum(q**(2*i+1)/(2*i+1) for i in range(64))
    return lo,lo+2*q**129/(129*(1-q*q))

def scaled_down(x,digits):
    return (x*10**digits).__floor__()/10**digits

def scaled_up(x,digits):
    return -scaled_down(-x,digits)

def area_from_source(name):
    source=Path(__file__).with_name(name+".lean").read_text(encoding="utf8")
    section=source.split("def cells :",1)[1].split("]",1)[0]
    cells=[tuple(map(F,re.findall(r"\(([-\d/]+)\)",line))) for line in section.splitlines() if ".mk " in line]
    return inner+sum((r-a)*((n-m)*(a+r)+2*(j-h))/2 for a,r,m,h,n,j in cells)

if __name__=="__main__":
    total_fixed=inner+2*physical_area(F(1,2),b,floor)
    # Round the partial sums outward before evaluating high rational powers.
    a,z=bracket(1024)
    lo=F(((a+total_fixed)*10**13).__floor__(),10**13)
    hi=F(((z+total_fixed)*10**13).__ceil__(),10**13)
    assert 0 < hi-lo < F(1,10**8)
    d0,d1=log_bounds(F(2))
    unit=10**12
    c0=isqrt(int(4*log_bounds(1/hi)[0]/d1*unit**2))
    c1=isqrt(int(4*log_bounds(1/lo)[1]/d0*unit**2))+1
    print("Optimal credited area in",str(lo),"to",str(hi))
    print("Limiting coefficient in trillionths:",c0,c1)
    print("Maximum further coefficient saving in trillionths:",2639735833346-c0)
    for label in ("SeamPoleMass","SeamPoleMass128"):
        mass=area_from_source(label)
        assert mass<lo
        print(label,"credited area in",[scaled_down(mass,12),scaled_up(mass,12)])
