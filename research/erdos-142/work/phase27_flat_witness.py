"""Build both Lean files for the constant-wall, positive-trim rational window."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

from phase9_three_lift_certificate import polygon, area, interiors_overlap
from phase19_shifted_area import axis_strips, log_enclosure
from phase27_flat_inner_source import inclusion

out = Path(__file__).resolve().parents[1] / "outputs"
e = Q(1, 10**9)
delta, L, A, B, cap = Q(3,67), Q(7,12), Q(7,12), Q(13,12), Q(29,24)
half, h, H = Q(1,2), Q(1,4), Q(3,8)
pole = L-e
start = Q(1,12)+2*e-delta
roof = [(0,start,0,h),(start,start+H-h,1,h-start),
        (start+H-h,L-H,0,H),(L-H,half,-1,L)]


def floor_majorant(x, m, b):
    # R(a/2) = b + m*a on this interval. Multiply by the positive
    # denominator to reduce the tangent comparison to a quadratic.
    ratio = (pole-x)/(pole-x/2)
    slope = (1+e)*(m*ratio-(b+m*x)*pole/(2*(pole-x/2)**2))
    intercept = (1+e)*(b+m*x)*ratio-slope*x
    unit = 10**9
    s = Q((slope*unit).__ceil__(),unit)
    c = Q((intercept*unit).__ceil__()+1,unit)
    q2=(1+e)*m-s/2
    q1=s*pole-c/2-(1+e)*(m*pole-b)
    q0=pole*(c-(1+e)*b)
    assert q2>0 and 4*q2*q0>q1*q1
    return c,s,-q1/(2*q2)


def polygons(mesh=64):
    unit = [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1),(-1,-1,-cap)]
    # Lower old, upper right, upper left.
    old = [
        [(1,0,half),(1,1,A),(-1,-1,-B),(2,1,half+A+delta)],
        [(1,0,half),(0,-1,2*e-half),(1,1,B+e)],
        [(-1,0,-half),(0,1,half),(1,1,B+e),(2,1,3*half-e)]]
    result = [(('old',k),polygon(unit+walls)) for k,walls in enumerate(old)]
    band = [(1,0,0),(-1,0,-half),(0,1,e),(0,-1,-H),(-1,-1,-L)]
    def lift(role,i,j,walls):
        poly=polygon(band+walls)
        if poly:
            result.append((role,[((1-a+i)/2,(1-L+a+n+j)/2) for a,n in reversed(poly)]))
    for i,j in ((1,0),(0,1)):
        lift(('odd',i,False),i,j,[(0,-1,-h)])
        lift(('odd',i,True),i,j,[(0,1,h),(1,-1,start-h)])
    # The segment with a/2 >= L-H can be omitted. The inner window
    # needs no estimate of its area.
    stops={Q(j,mesh) for j in range(mesh//2+1)}
    stops.update(t for l,r,_,_ in roof for x in (l,r) for t in (x,2*x) if t<=half)
    stops=sorted(stops)
    for l,r in zip(stops,stops[1:]):
        mid=(l+r)/2
        top=next(i for i,(p,q,_,_) in enumerate(roof) if p<mid<q)
        k=next(i for i,(p,q,_,_) in enumerate(roof) if p<mid/2<q)
        if k==3:
            continue
        _,_,m,b=roof[k]
        c,s,w=floor_majorant(mid,Q(m,2),b)
        _,_,top_s,top_b=roof[top]
        lift(('zero',top,k,c,s,w),0,0,
             [(1,0,l),(-1,0,-r),(-s,1,c),(top_s,-1,-top_b)])
    for (_,p),(_,q) in combinations(result,2):
        assert not interiors_overlap(p,q)
    return result


def window(parts,total):
    cells=',\n'.join('  Cell.mk '+' '.join(f'({v})' for v in row) for _,row in parts)
    return f"""import RationalTrapezoidMass

/-! An exact positive-trim inner window for the flat old wall. -/
namespace FlatCornerWindow
open RationalTrapezoidMass MeasureTheory
noncomputable section

def cells : List Cell := [
{cells}]

def witness : Set (ℝ × ℝ) := window cells
def area : ℝ := {total}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem separated : cells.Pairwise Cell.separated := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid : cells.all (fun c => decide c.valid) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem exactMass : mass cells = ({total}:ℚ) := by decide +kernel

theorem volume_witness : volume witness = ENNReal.ofReal area := by
  unfold witness
  rw [volume_window cells (fun c hc => of_decide_eq_true ((List.all_eq_true.mp valid) c hc)) separated,
    exactMass]
  norm_num [area]

theorem measurable_witness : MeasurableSet witness := measurable_window cells

#print axioms volume_witness
end
end FlatCornerWindow
"""


def main():
    shapes=polygons()
    parts=[(role,row) for role,p in shapes for row in axis_strips(p)]
    total=sum(area(p) for _,p in shapes)
    assert total==sum((r-l)*((d-b)*(r+l)/2+v-u) for _,(l,r,b,u,d,v) in parts)
    # Round the positive rational area outward before bracketing the logarithm.
    unit=10**14
    lo,hi=Q((total*unit).__floor__(),unit),Q((total*unit).__ceil__(),unit)
    assert lo<total<hi
    clo=isqrt((10**18*4*log_enclosure(1/hi)[0]/log_enclosure(Q(2))[1]).__floor__())
    chi=1+isqrt((10**18*4*log_enclosure(1/lo)[1]/log_enclosure(Q(2))[0]).__floor__())
    assert chi<Q('2.6465')*10**9
    print('Open polygons',len(shapes),'disjoint physical trapezoids',len(parts))
    print('Exact area',total)
    print('Area enclosure',lo,hi)
    print('Coefficient numerator bounds, denominator 10^9',clo,chi)
    (out/'FlatCornerWindow.lean').write_text(window(parts,total),encoding='utf8')
    (out/'FlatCornerInner.lean').write_text(inclusion(parts,roof),encoding='utf8')

if __name__=='__main__':
    main()
