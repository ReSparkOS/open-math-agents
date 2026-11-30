"""Independent physical-area and midpoint-tile containment audit.

Accepts a public RidgeAreaWindow.lean or RidgeAreaFineWindow.lean source.
The arithmetic audit uses the standard library. Add --geometry (requires
z3-solver) for a universal real containment test for each individual cell.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re

def raw_data(source):
    s=source.read_text(encoding="utf8")
    cells=[]
    field=r"\((-?\d+(?:/\d+)?)\)"
    for line in s.split("def cells : List Cell := [",1)[1].split("]",1)[0].splitlines():
        if line.strip():
            match=re.fullmatch(r"\s*Cell\.mk\s+"+r"\s+".join([field]*6)+r",?\s*",line)
            if not match:raise ValueError("Unexpected cell: "+line)
            cells.append(tuple(map(Q,match.groups())))
    stated=Q(re.search(r"^def area : ℝ := (\d+/\d+)$",s,flags=re.M)[1])
    return cells,stated

def area_audit(cells):
    knots=sorted({x for c in cells for x in c[:2]})
    total=Q(0)
    assert all(l<r for l,r,*_ in cells)
    for a,b in zip(knots,knots[1:]):
        mid=(a+b)/2
        active=sorted((m*mid+k,n*mid+h,m,k,n,h) for l,r,m,k,n,h in cells if l<mid<r)
        top=[Q(0),Q(0)]
        for _,__,m,k,n,h in active:
            bottom=[m*a+k,m*b+k]
            newtop=[n*a+h,n*b+h]
            assert all(0<=old<=lo<=hi<=1 for old,lo,hi in zip(top,bottom,newtop))
            total+=(b-a)*(sum(newtop)-sum(bottom))/2
            top=newtop
    return total

def log_bounds(value):
    t=(value-1)/(value+1)
    assert 0<t<1
    k=55
    first=sum(2*t**(2*j+1)/(2*j+1) for j in range(k))
    return first,first+2*t**(2*k+1)/((2*k+1)*(1-t**2))

def inside(cells):
    import z3 as z
    x,y=z.Reals("x y")
    e=Q(1,10**9); half=Q(1,2); L=Q(18,31); d=Q(23,500)
    h=3*(L-half); H=Q(23,62); T=L-half+2*e-d; C=L-e
    def unit(u,v):
        return z.And(u>0,u<1,v>0,v<1)
    s=x+y
    old=z.And(unit(x,y),s<(3-L)/2,z.Or(
        z.And(x>half,s>L,s<L+half,x-half+s-L>d),
        z.And(x>half,y<half-2*e,s>L+half+e),
        z.And(x<half,y>half,s>L+half+e,2*x+y>3*half-e)))
    def sheet(i,j):
        u,v=2*x-i,2*y-j
        a=1-u
        n=u+v-(2-L)
        strip=z.And(unit(u,v),n>e,n<H,a<half,z.Or(n<h,a>n-h+T))
        if i+j:return strip
        # min(p,q,max(r,s)) < rhs/k is a union of two single tests
        # and a joint pair, since k is positive throughout this strip.
        weight=(1+e)*(C-a)
        rhs=n*(C-a/2)
        return z.And(strip,z.Or((L-a/2)*weight<rhs,H*weight<rhs,
                                z.And(h*weight<rhs,(h+a/2-T)*weight<rhs)))
    outside=z.Not(z.Or(old,sheet(0,1),sheet(1,0),sheet(0,0)))
    for i,(l,r,m,k,n,h0) in enumerate(cells):
        sol=z.SolverFor("QF_NRA")
        sol.add(x>l,x<r,y>m*x+k,y<n*x+h0,outside)
        status=sol.check()
        if status!=z.unsat:
            raise ValueError((i,status,sol.model() if status==z.sat else sol.reason_unknown()))
    print("whole-cell containment checks",len(cells),"UNSAT")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("window",type=Path)
    p.add_argument("coefficient",type=Q)
    p.add_argument("--geometry",action="store_true")
    args=p.parse_args()
    cells,stated=raw_data(args.window)
    area=area_audit(cells)
    assert 0<area<1 and area==stated
    assert 4*log_bounds(1/area)[1]<args.coefficient**2*log_bounds(Q(2))[0]
    print("cells",len(cells),"exact physical union area",area)
    print("coefficient strictly below",args.coefficient)
    if args.geometry:inside(cells)

if __name__=="__main__":
    main()

