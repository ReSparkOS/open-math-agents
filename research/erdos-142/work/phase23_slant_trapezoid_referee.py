"""Audit the actual Lean strips for the paired-slant construction in physical coordinates."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import re
from phase23_variable_trapezoid_referee import vertices, horizontal_area, cross, edges, log_bounds, z3, zq

ROOT=Path(__file__).resolve().parents[1]
MASS=F(17861847927463901029561156307448712867975723329817228437867,
       60292142505394371636713116003818109140992000000000000000000)


def read_witness():
    text=(ROOT/"outputs/SlantCutArea.lean").read_text(encoding="utf8")
    assert 'def trim : ℝ := 1/1000000000' in text
    source=text.split('private def strips : List Strip := [',1)[1].split(']',1)[0]
    out=[]
    for line in source.strip().splitlines():
        pattern='Strip.mk '+' '.join([r'\((-?\d+(?:/\d+)?)\)']*6)
        row=re.fullmatch(pattern,line.strip().rstrip(','))
        assert row,line
        out.append(tuple(map(F,row.groups())))
    assert len(out)==74
    return out


def tilted_parts(x,y):
    A,B,c=map(zq,(F(67,112),F(123,112),F(191,160)))
    L,h,H,T,D,K=map(zq,(F(49,80),F(173,560),F(453,1120),F(11,112),F(107,560),F(239,2240)))
    xi,e,half=map(zq,(F(1,256),F(1,10**9),F(1,2)))
    pole=L-xi
    tau=lambda s:xi*(zq(F(11,20))+zq(F(9,4))*(c-s))
    ta=T+tau(B)
    slope=1-zq(F(9,4))*xi
    unit=lambda a,b:z3.And(0<a,a<1,0<b,b<1)
    mini=lambda a,b:z3.If(a<b,a,b)
    maxi=lambda a,b:z3.If(a>b,a,b)
    s=x+y
    old=z3.And(unit(x,y),s<c,z3.Or(z3.And(x>half,s>A,s<B),
        z3.And(x>half,y<half-tau(s),s>B+e),
        z3.And(x<half,y>half,s>B+e,s+x>3*half+e-tau(s))))
    result={'old':old}
    for i,j in ((1,0),(0,1),(0,0)):
        a,b=1+i-2*x,1+j-2*y
        n=L-a-b
        z=D+2*n
        end=z3.If(z>h,ta+slope*(z-h),0)
        keep=z3.And(0<a,a<half,b>0,0<n,e<n,n<H,z3.Or(n<h,a>ta+slope*(n-h)),
                    z3.Or(n>K,n*(pole-end)<(pole-a)*z))
        if i==j:
            roof=mini(L-a/2,mini(H,h+maxi(zq(0),(a/2-ta)/slope)))
            keep=z3.And(keep,(1+e)*roof*(pole+e-a)<n*(pole+e-a/2))
        result[f'tag{i}{j}']=keep
    return result


if __name__=='__main__':
    strips=read_witness()
    polys=list(map(vertices,strips))
    union,levels=horizontal_area(polys)
    shoelace=sum(sum(cross(p,q) for p,q in edges(poly))/2 for poly in polys)
    assert union==shoelace==MASS
    print(len(strips),'trapezoids;',len(list(combinations(strips,2))),'pairs disjoint;',
          levels,'horizontal bands. Exact union area:',union)
    x,y=z3.Reals('audit_x audit_y')
    membership=tilted_parts(x,y)
    counts={}
    for idx,(row,poly) in enumerate(zip(strips,polys)):
        center=tilted_parts(*[zq(sum(p[c] for p in poly)/4) for c in (0,1)])
        tags=[name for name,v in center.items() if z3.is_true(z3.simplify(v))]
        assert len(tags)==1,(idx,tags)
        l,r,m,b,k,c=row
        check=z3.SolverFor('QF_NRA')
        check.add(zq(l)<x,x<zq(r),zq(m)*x+zq(b)<y,y<zq(k)*x+zq(c),z3.Not(membership[tags[0]]))
        assert check.check()==z3.unsat,(idx,check)
        counts[tags[0]]=1+counts.get(tags[0],0)
    scale=10**17
    lo,hi=log_bounds(1/MASS)
    l2,h2=log_bounds(F(2))
    c0=isqrt((4*scale**2*lo/h2).__floor__())
    c1=1+isqrt((4*scale**2*hi/l2).__floor__())
    assert F(c1,scale)<F('2.6495952')
    print('Exact checks of entire open regions:',counts)
    print(c0,'< 10^17 * coefficient <',c1)

