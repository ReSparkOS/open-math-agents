"""Rational interior witness for the optimized triangular lower-corner trade.

The original upper-old polygons and the physical coordinate map are unchanged.
The new shoulder slopes agree with the old ones, while every intercept loses u.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import log2, sqrt
from pathlib import Path

from phase23_piecewise_slant import Slants
from phase23_slant_parameter_certificate import logrange
from phase23_piecewise_witness import (
    tile, A, B, c, h, T, D, H, K, C0, L, e, C,
    support_intervals, tangent, polygon, area, axis_strips, interiors_overlap,
)

OUT = Path(__file__).resolve().parents[1] / "outputs"
profile = Slants(tile, (Q(1,48), Q(3,32), Q(1,6)))
v = Q(33,1024)
u = v * min(slope for _, slope in profile.slants)
assert u == Q(1582811241,51170059264)
profile.slants = [(offset-u, slope) for offset, slope in profile.slants]

def guarded_support(n,tall,idx):
    b,g=profile.slants[idx] if tall else (0,0)
    V=C0-b+g*h
    m=g-D*V/(D+2*n)**2
    r=C0+g*n-n*V/(D+2*n)-m*n
    return r,m

def shapes(mesh=52):
    roof=profile.roof_intervals()
    tau=[(-2*tile.xi*mu,tile.xi*(lam+2*mu*c)) for lam,mu in profile.tangents]
    square=[(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-c)]
    polys=[]
    def old(role,facets):
        p=polygon(square+facets)
        if p: polys.append((role,p))
    half=Q(1,2)
    g = min(slope for _, slope in profile.slants)
    old(('old',0,0),[(1,0,half),(1,1,A),(-1,-1,-B),(1+g,g,half+g*A+u)])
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

def parts(mesh=52):
    return [(role,row) for role,p in shapes(mesh) for row in axis_strips(p)]


def write_area(parts,mass):
    cells=',\n'.join('  Cell.mk '+' '.join(f'({v})' for v in row) for _,row in parts)
    lean=f"""import RationalTrapezoidMass

/-! Rational inner trapezoids for the lower-corner trade. -/
namespace CornerOptimalWindow
open RationalTrapezoidMass MeasureTheory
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
end CornerOptimalWindow
"""
    (OUT/'CornerOptimalWindow.lean').write_text(lean,encoding='utf8')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--mesh',type=int,default=52)
    args=parser.parse_args()
    polys=shapes(args.mesh)
    strips=[(role,row) for role,p in polys for row in axis_strips(p)]
    mass=sum(area(p) for _,p in polys)
    trap_mass=sum((right-left)*((high-low)*(left+right)/2+offset_high-offset_low)
                  for _,(left,right,low,offset_low,high,offset_high) in strips)
    assert mass==trap_mass
    write_area(strips,mass)
    print('Open polygons',len(polys),'physical vertical trapezoids',len(strips))
    print('Exact area',mass)
    print('Area decimal',float(mass),'coefficient decimal',2*sqrt(log2(1/float(mass))))
    if args.mesh==52:
        lower=Q((10**12*mass).__floor__(),10**12)
        upper=lower+Q(1,10**12)
        assert lower<mass<upper
        log2_lo,log2_hi=logrange(Q(2))
        c_lo=Q(int(10**9*2*sqrt(log2(1/float(mass)))),10**9)
        c_hi=c_lo+Q(1,10**9)
        assert c_lo**2*log2_hi<4*logrange(1/upper)[0]
        assert 4*logrange(1/lower)[1]<c_hi**2*log2_lo
        print('Exact coefficient enclosure',c_lo,c_hi)
