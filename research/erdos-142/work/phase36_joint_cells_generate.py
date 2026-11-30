from fractions import Fraction as F
from itertools import product
from pathlib import Path
from phase36_joint_ridge import data, E
from torus_polygons import cut, scale
root=Path(__file__).resolve().parents[1]
ds=[(1,0),(0,1),(1,1),(2,1)]
L,delta,h,D=F(153,265),F(35,702),F(1,365),F(9,848)
polys,affine,zero,A,cap,tri,mass=data(L,delta,h,D)
polys+= [cut(scale(p,1,(-F(1,2),0)),[(1,0,L/2+D)]) for p in polys[3:5]]
bounds=[]
for i,p in enumerate(polys):
    row=[(min(a*x+b*y for x,y in p),max(a*x+b*y for x,y in p)) for a,b in ds]
    if i>=7: row[2]=(max(F(18,25),row[2][0]),row[2][1])
    bounds.append(row)
prefix='''import Mathlib.Tactic

/-! Rational support bounds for the old pieces and the open upper-corner triangle. -/
namespace JointCornerCells
abbrev Pt := ℝ × ℝ
noncomputable section

def A : ℝ := 209/265
def D : ℝ := 9/848
def η : ℝ := 1/100000000
def cap : ℝ := 37801900001358019/2716038000000000000
def v (p : Pt) : ℝ := p.1+p.2-(1+A)
def Tri (p : Pt) : Prop := p.1<A+D ∧ p.2<1 ∧ 1+A+η<p.1+p.2 ∧ (p.1-A)+v p<cap

def OldHull : Fin 9 → Pt → Prop
'''
coords=['p.1','p.2','(p.1+p.2)','(2*p.1+p.2)']
for i,bs in enumerate(bounds):
    prefix+='  | '+str(i)+', p => '+' ∧ '.join(f'(({l} : ℝ) ≤ {x} ∧ {x} ≤ ({h} : ℝ))' for x,(l,h) in zip(coords,bs))+'\n'
target=root/'outputs/JointCornerCells.lean'
target.write_text(prefix+'\nend\nend JointCornerCells\n',encoding='utf8')
td=[(min(a*x+b*y for x,y in tri),max(a*x+b*y for x,y in tri)) for a,b in ds]
unsep=[]
for i,j,k,l in product(range(9),range(9),range(2),range(2)):
    possible=[]
    for di,(a,b) in enumerate(ds):
        lo,hi=td[di]; lo+=a*k+b*l; hi+=a*k+b*l
        pll,ph=bounds[i][di]; ql,qh=bounds[j][di]
        if ph+qh<=lo or pll+ql>=hi: possible.append(di)
    if not possible: unsep.append((i,j,k,l))
print('one-direction failures',unsep)
from torus_polygons import add as polyadd, scale, cut
bad=cut(polyadd(scale(tri,2),scale(tri,-1)),[(1,1,1+A)])
bd=[(min(a*x+b*y for x,y in bad),max(a*x+b*y for x,y in bad)) for a,b in ds]
print('triangle projections:',td)
print('bad residual projections:',bd)
badcases=[]
for i,s,t,k,l in product(range(9),range(2),range(2),range(2),range(2)):
    if s+t>1: continue
    choices=[]
    for di,(a,b) in enumerate(ds):
        pl,ph=bounds[i][di]; lo,hi=bd[di]
        shift=2*(a*k+b*l)-(a*s+b*t)
        if 2*ph<=lo+shift or 2*pl>=hi+shift: choices.append(di)
    if not choices: badcases.append((i,s,t,k,l))
print('mixed one-direction failures',badcases)
paths=['.1','.2.1','.2.2.1','.2.2.2']
vec=lambda xs:[xs[0],xs[1],f'({xs[0]}+{xs[1]})',f'(2*{xs[0]}+{xs[1]})']
def bspec(ds,expr):
    return ' ∧ '.join(f'(({lo} : ℝ) < {w} ∧ {w} < ({hi} : ℝ))' for (lo,hi),w in zip(ds,expr))
src=prefix+'''
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
private theorem triangle_projections {w : Pt} (h : Tri w) :
    '''+bspec(td,vec(['w.1','w.2']))+''' := by
  rcases h with ⟨hx,hy,hs,hk⟩
  dsimp [A,D,η,v,cap] at *
  repeat' apply And.intro
  all_goals linarith only [hx,hy,hs,hk]

private theorem residual_projections {m e : Pt} (hm : Tri m) (he : Tri e)
    (bad : v e < 2*v m) :
    '''+bspec(bd,vec(['(2*m.1-e.1)','(2*m.2-e.2)']))+''' := by
  rcases hm with ⟨mx,my,ms,mk⟩
  rcases he with ⟨ex,ey,es,ek⟩
  dsimp [A,D,η,v,cap] at *
  repeat' apply And.intro
  all_goals linarith only [mx,my,ms,mk,ex,ey,es,ek,bad]
'''
def emit_no(i,j,k,l):
    for n,(a,b) in enumerate(ds):
        low,hi=td[n]; low+=a*k+b*l; hi+=a*k+b*l
        pl,ph=bounds[i][n]; ql,qh=bounds[j][n]
        if ph+qh<=low: side,opp='2','1'
        elif pl+ql>=hi: side,opp='1','2'
        else: continue
        path=paths[n]
        eq=', '.join(name for coeff,name in zip((a,b),('ex','ey')) if coeff)
        return f'  · linarith only [hp{path}.{side}, hz{path}.{side}, t{path}.{opp}, {eq}]\n'
    raise AssertionError()
def emit_mix(i,s,t,k,l):
    if s+t>1:
        return '  · norm_num at valid\n'
    for n,(a,b) in enumerate(ds):
        lo,hi=bd[n]; shift=2*(a*k+b*l)-(a*s+b*t)
        pl,ph=bounds[i][n]
        if 2*ph<=lo+shift: side,opp='2','1'
        elif 2*pl>=hi+shift: side,opp='1','2'
        else: continue
        path=paths[n]
        eq=', '.join(name for coeff,name in zip((a,b),('ex','ey')) if coeff)
        return f'  · linarith only [hp{path}.{side}, r{path}.{opp}, {eq}]\n'
    raise AssertionError()

params1='''
    (hw : Tri w) {k l : ℤ} (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1)
    (ex : p.1+z.1=w.1+k) (ey : p.2+z.2=w.2+l) : False'''
params2='''
    (he : Tri e) (hm : Tri m) {s t k l : ℤ} (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1)
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (valid : s+t≤1)
    (ex : p.1+(e.1+s)/2=m.1+k) (ey : p.2+(e.2+t)/2=m.2+l) : 2*v m≤v e'''
for i in range(9):
    src+=f'\nprivate theorem no_sum{i} {{j : Fin 9}} {{p z w : Pt}} (hp : OldHull {i} p) (hz : OldHull j z)'+params1+''' := by
  have t := triangle_projections hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
'''
    for j,k,l in product(range(9),range(2),range(2)):
        src+=emit_no(i,j,k,l)
    src+=f'\nprivate theorem mix{i} {{p e m : Pt}} (hp : OldHull {i} p)'+params2+''' := by
  by_contra! bad
  have r := residual_projections hm he bad
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero, Int.cast_one] at ex ey
'''
    for s,t,k,l in product(range(2),repeat=4): src+=emit_mix(i,s,t,k,l)
src+='''
theorem no_old_sum {i j : Fin 9} {p z w : Pt} (hp : OldHull i p) (hz : OldHull j z)'''+params1+''' := by
  fin_cases i
'''+''.join(f'  · exact no_sum{i} hp hz hw hk hl ex ey\n' for i in range(9))
src+='''
theorem mixed_gain {i : Fin 9} {p e m : Pt} (hp : OldHull i p)'''+params2+''' := by
  fin_cases i
'''+''.join(f'  · exact mix{i} hp he hm hs ht hk hl valid ex ey\n' for i in range(9))
src+='''
#print axioms no_old_sum
#print axioms mixed_gain

end
end JointCornerCells
'''
target.write_text(src,encoding='utf8')
