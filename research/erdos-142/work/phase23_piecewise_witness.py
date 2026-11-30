"""Exact rational trapezoid witness at the three-support paired slant."""
from fractions import Fraction as Q
from itertools import combinations
from math import log2,sqrt
from pathlib import Path

from phase23_piecewise_slant import Tile,Slants
from phase9_three_lift_certificate import polygon,area,interiors_overlap
from phase19_shifted_area import axis_strips

tile=Tile(Q(13,42),Q(8,13),Q(1,98),Q(23,42),Q(33,29),Q(1,10**9))
profile=Slants(tile,[Q(1,48),Q(3,32),Q(1,6)])
A,B,c,h,T,D,H,K,_,_,C0=tile.derive()
L,e=tile.L,tile.eps
C=C0+e
OUT=Path(__file__).resolve().parents[1]/'outputs'

def support_intervals(lines,left,right):
    cuts={left,right}
    for (u,b),(v,r) in combinations(lines,2):
        if u!=v:
            x=(b-r)/(v-u)
            if left<x<right: cuts.add(x)
    pieces=[]
    for p,q in zip(sorted(cuts),sorted(cuts)[1:]):
        x=(p+q)/2
        i=min(range(len(lines)),key=lambda j: lines[j][0]*x+lines[j][1])
        if pieces and pieces[-1][-1]==i: pieces[-1]=(pieces[-1][0],q,i)
        else: pieces.append((p,q,i))
    return pieces

def guarded_support(n,tall,idx):
    b,g=profile.slants[idx] if tall else (0,0)
    V=C0-b+g*h
    m=g-D*V/(D+2*n)**2
    r=C0+g*n-n*V/(D+2*n)-m*n
    return r,m

def tangent(a,m,r):
    ratio=(C-a)/(C-a/2)
    slope=(1+e)*(m*ratio-(r+m*a)*C/(2*(C-a/2)**2))
    intercept=(1+e)*(r+m*a)*ratio-slope*a
    unit=10**9
    s=Q((slope*unit).__ceil__(),unit)
    b=Q((intercept*unit).__ceil__()+1,unit)
    q2=(1+e)*m-s/2; q1=s*C-b/2-(1+e)*(m*C-r); q0=C*(b-(1+e)*r)
    assert q2>0 and 4*q2*q0>q1*q1
    return b,s,-q1/(2*q2)

def shapes(mesh=52):
    roof=profile.roof_intervals()
    tau=[(-2*tile.xi*mu,tile.xi*(lam+2*mu*c)) for lam,mu in profile.tangents]
    square=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    polys=[]
    def old(role,facets):
        p=polygon(square+facets)
        if p: polys.append((role,p))
    old(('old',0),[(1,0,Q(1,2)),(1,1,A),(-1,-1,-B)])
    # tau(s) is a minimum. This makes old-right a union and old-left an intersection.
    for lo,hi,i in support_intervals(tau,B+e,c):
        m,r=tau[i]
        old(('old',1,i),[(1,0,Q(1,2)),(1,1,lo),(-1,-1,-hi),(-m,-1-m,r-Q(1,2))])
    left=[(2+m,1+m,Q(3,2)+e-r) for m,r in tau]
    old(('old',2),[(-1,0,Q(-1,2)),(0,1,Q(1,2)),(1,1,B+e)]+left)
    band=[(1,0,0),(-1,0,Q(-1,2)),(0,1,e),(0,-1,-H),(-1,-1,-L)]
    def add(role,i,j,facets):
        p=polygon(band+facets)
        if p:
            polys.append((role,[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(p)]))
            return True
        return False
    split=(h-D)/2
    # Guard functions may change active support inside a band. Keep all three
    # tangent lower bounds, which certifies the true minimum directly.
    cuts=[e,split,Q(85,1000),Q(95,1000),Q(1,10),K]
    centers=[split-Q(2,1000),Q(83,1000),Q(91,1000),Q(98,1000),Q(103,1000)]
    assert cuts==sorted(cuts)
    for i,j in ((1,0),(0,1)):
        for k,(lo,hi,center) in enumerate(zip(cuts,cuts[1:],centers)):
            lines=[guarded_support(center,k!=0,u) for u in range(3 if k else 1)]
            add(('odd_low',i,k),i,j,[(0,1,lo),(0,-1,-hi)]+[(-1,m,-r) for r,m in lines])
        add(('odd_mid',i),i,j,[(0,1,K),(0,-1,-h)])
        lines=[(g,b-g*h) for b,g in profile.slants]
        for lo,hi,k in support_intervals(lines,h,H):
            m,r=lines[k]
            add(('odd_high',i,k),i,j,[(0,1,lo),(0,-1,-hi),(1,-m,r)])
    cuts=sorted({Q(j,mesh) for j in range(mesh//2+1)} |
                {s for seg in roof for v in seg[:2] for s in (v,2*v) if s<=Q(1,2)})
    for lo,hi in zip(cuts,cuts[1:]):
        mid=(lo+hi)/2
        k=next(i for i,(p,q,m,r) in enumerate(roof) if p<=mid/2<=q)
        roofid=next(i for i,(p,q,m,r) in enumerate(roof) if p<=mid<=q)
        floor_m,floor_r=roof[k][2:]
        r,s,w=tangent(mid,floor_m/2,floor_r)
        top_m,top_r=roof[roofid][2:]
        top_index=max(range(3),key=lambda i:(mid-profile.slants[i][0])/profile.slants[i][1])
        add(('zero',roofid,k,w,r,s,top_index),0,0,
            [(1,0,lo),(-1,0,-hi),(-s,1,r),(top_m,-1,-top_r),(0,1,K)])
    assert all(not interiors_overlap(p,q) for (_,p),(_,q) in combinations(polys,2))
    return polys

def write_area(parts,mass):
    cells=',\n'.join('  Cell.mk '+' '.join(f'({v})' for v in row) for _,row in parts)
    lean=f"""import RationalTrapezoidMass
import ShiftedCutConstant

/-! Rational inner trapezoids for the three-support tile. -/
namespace ThreeSupportWindow
open RationalTrapezoidMass MeasureTheory
open private log_two_bounds from ShiftedCutConstant
noncomputable section

def cells : List Cell := [
{cells}]

def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := {mass}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem pairCertificate : cells.Pairwise Cell.separated := by decide +kernel

set_option maxRecDepth 100000 in
private theorem validCertificate : cells.all (fun c => decide c.valid) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem massCertificate : mass cells = ({mass}:ℚ) := by decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  unfold witness
  rw [volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp validCertificate) c hc)) pairCertificate,
    massCertificate]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

#print axioms volume_witness
end
end ThreeSupportWindow
"""
    (OUT/'ThreeSupportWindow.lean').write_text(lean,encoding='utf8')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--mesh',type=int,default=52)
    args=parser.parse_args()
    polys=shapes(args.mesh)
    parts=[(role,row) for role,p in polys for row in axis_strips(p)]
    mass=sum(area(p) for _,p in polys)
    write_area(parts,mass)
    print('Open polygons',len(polys),'physical vertical trapezoids',len(parts))
    print('Exact area',mass)
    print('Area decimal',float(mass),'coefficient decimal',2*sqrt(log2(1/float(mass))))
