"""Generate rational supporting planes for the old+old exclusion in the tilted seam."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import re
from torus_polygons import rect,cut,scale
root=Path(__file__).resolve().parents[1]
dirs=[(1,0),(0,1),(1,1),(2,1),]
names=['p.1','p.2','(p.1+p.2)','(2*p.1+p.2)']
def proj(poly,q):
    a,b=q;s=[a*x+b*y for x,y in poly];return min(s),max(s)
src=(root/'outputs'/'JointCornerCells.lean').read_text(encoding='utf-8-sig')
orig=[[F(x) for x in re.findall(r'\((-?\d+(?:/\d+)?) : ℝ\)',line)] for line in src.splitlines() if re.match(r'  \| \d+, p =>',line)]
assert len(orig)==9 and all(len(row)==8 for row in orig)
shapes=[]
for i,vals in enumerate(orig):
    hs=[v for j,(a,b) in enumerate(dirs[:4]) for v in ((a,b,vals[2*j]),(-a,-b,-vals[2*j+1]))]
    if i>=7:hs.append((1,1,F(19,25)))
    shapes.append(cut(rect(),hs))
A=F(209,265);D=F(9,848);R=F(37801900001358019,2716038000000000000);eta=F(1,10**8)
tri=cut(rect(),[(-1,0,-A-D),(0,-1,-1),(1,1,1+A+eta),(-2,-1,-1-2*A-R)])
for i,j in [(0,0),(0,1),(1,0)]:shapes.append(scale(tri,F(1,2),(F(i,2),F(j,2))))
cells=[[proj(p,v) for v in dirs] for p in shapes]
base=[proj(cut(rect(),[(1,0,F(1,2)),(-2,-1,-2*A-R),(0,1,0),(0,-1,-F(2,25))]),v) for v in dirs]
def spec(row,seq=names,sign='≤'):
    return ' ∧ '.join(f'(({l} : ℝ) {sign} {s} ∧ {s} {sign} ({u} : ℝ))' for (l,u),s in zip(row,seq))
s='''import JointCornerMass
import JointCornerHull

/-! Exact supporting planes for every old cell after the tilted bottom cut. -/
namespace RisingSeamSupport
open RefinedRowGeometry (Pt lift)
open JointCornerBase (params)

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

def Cell : Fin 12 → Pt → Prop
'''
for i,row in enumerate(cells):s+=f'  | {i},p => '+spec(row)+'\n'
s+='''
private theorem strong_zero {w : Pt} (hs : params.strip w) (sc : params.scorePatch w)
    (crop : (153/530+9/848 : ℝ)<(lift w 0 0).1) : 19/25<(lift w 0 0).1+(lift w 0 0).2 := by
  let a := RefinedRowGeometry.a w
  have half : a<1/2 := hs.2.2.2.1
  have small : a<201/500 := by
    norm_num [lift] at crop
    dsimp [a,RefinedRowGeometry.a]; linarith only [crop]
  have roof : (23/100:ℝ)≤params.roof (a/2) := by
    simp only [JointRidgeParameters.Data.roof,le_min_iff]
    refine ⟨?_,?_,le_trans ?_ (le_max_left _ _)⟩
    · dsimp [params]; linarith only [half]
    · norm_num [JointRidgeParameters.Data.H,JointRidgeParameters.Data.h,JointRidgeParameters.Data.V,params]
    · norm_num [JointRidgeParameters.Data.h,params]
  have pos : 0<params.C-a := by dsimp [JointRidgeParameters.Data.C,params]; linarith only [small]
  have den : 0<params.C-a/2 := by dsimp [JointRidgeParameters.Data.C,params]; linarith only [small]
  have ratio : (9/20)*(params.C-a/2)≤params.C-a := by
    dsimp [JointRidgeParameters.Data.C,params]; linarith only [small]
  have lo := mul_le_mul_of_nonneg_right roof pos.le
  have prodpos : 0≤params.roof (a/2)*(params.C-a) := by linarith only [lo,pos]
  have trim := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+params.e by norm_num [params]) prodpos
  change (1+params.e)*params.roof (a/2)*(params.C-a)<params.n w*(params.C-a/2) at sc
  rw [mul_assoc] at sc
  have cmp : (207/2000)*(params.C-a/2)<params.n w*(params.C-a/2) := by linarith only [ratio,lo,trim,sc]
  have n : 207/2000<params.n w := by
    by_contra! u
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right u den.le)) cmp
  dsimp [JointRidgeParameters.Data.n,params] at n
  dsimp [lift]; push_cast; linarith only [n]

private theorem low_or {p : Pt} (hp : p∈JointCornerMass.oldWitness) :
    1/2<p.1 ∨ 1/2<p.2 ∨ 19/25<p.1+p.2 := by
  obtain ⟨raw,cut,_⟩ := JointCornerMass.old_mem hp
  rcases raw with hp|⟨w,i,j,hq,rfl⟩
  · rcases hp.2.2 with h|h|h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.2.1)
  · rcases hq with ⟨hs,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,sc⟩⟩
    · apply Or.inl
      have t := hs.1.1
      norm_num [lift]; linarith only [t]
    · apply Or.inr ∘ Or.inl
      have t := hs.1.2.2.1
      norm_num [lift]; linarith only [t]
    · have xc : (153/530+9/848 : ℝ)<(lift w 0 0).1 := by
        rcases cut with c|c|c
        · have u := hs.1.2.1
          norm_num [lift] at c ⊢; linarith only [c,u]
        · have u := hs.1.2.2.2
          norm_num [lift] at c ⊢; linarith only [c,u]
        · exact c
      exact Or.inr (Or.inr (strong_zero hs sc xc))

theorem covered {p : Pt} (hp : p∈JointCornerMass.witness) :
    ∃ i, Cell i p := by
  rcases hp with h|h
  · obtain ⟨i,hi⟩ := JointCornerGeometry.old_covered (JointCornerMass.old_mem h)
    have low := low_or h
    fin_cases i
'''
for i in range(9):
    s+=f'    · refine ⟨{i},?_⟩\n      change JointCornerCells.OldHull {i} p at hi\n      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩\n'
    if i>=7:
        s+='      have q : (19/25:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]\n'
    s+='      dsimp [Cell]; repeat\' apply And.intro\n      all_goals linarith only [x,X,y,Y,z,Z,f,F'+(',q' if i>=7 else '')+']\n'
s+='''
  · obtain ⟨w,i,j,ht,tg,rfl⟩ := JointCornerFrame.patch_of_raw (JointCornerMass.new_mem h)
    obtain ⟨hu,wx,wy,wl,wr⟩ := ht
    rcases tg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
'''
for i in range(9,12):
    s+=f'    · refine ⟨{i},?_⟩\n      dsimp [JointCornerFrame.A,JointCornerFrame.η,JointCornerFrame.cap,JointCornerFrame.level,JointCornerFrame.D] at wx wy wl wr\n      norm_num [Cell,lift]\n      repeat\' apply And.intro\n      all_goals linarith only [wx,wy,wl,wr]\n'
s+='\n#print axioms covered\nend\nend RisingSeamSupport\n'
(root/'outputs'/'RisingSeamSupport.lean').write_text(s,encoding='utf-8')
x='''import RisingSeamSupport

/-! Exact modular exclusion for sums of two clipped old points. -/
namespace RisingSeamSeparation
open RefinedRowGeometry (Pt)
open RisingSeamSupport (Cell)
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def Base (w : Pt) := 1/2<w.1 ∧ 2*w.1+w.2<4321967500001358019/2716038000000000000 ∧ 0<w.2 ∧ w.2<2/25

private theorem base_support {p : Pt} (h : Base p) :
    '''+spec(base,sign='<')+''' := by
  obtain ⟨a,b,c,d⟩ := h
  repeat' apply And.intro
  all_goals linarith only [a,b,c,d]
'''
paths=['.1','.2.1','.2.2.1','.2.2.2']
args=''' (hw : Base w) {k l : ℤ}
    (hk : k=0 ∨ k=1) (hl : l=0 ∨ l=1) (skip : ¬(k=1 ∧ l=0)) (ex : p.1+q.1=w.1+k) (ey : p.2+q.2=w.2+l) : False'''
for i in range(12):
    x+=f'\nprivate theorem step{i} {{j : Fin 12}} {{p q w : Pt}} (hp : Cell {i} p) (hq : Cell j q)'+args+''' := by
  have t := base_support hw
  fin_cases j <;> rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;>
    simp only [Int.cast_zero,Int.cast_one] at ex ey
'''
    for j,k,l in product(range(12),range(2),range(2)):
        if (k,l)==(1,0):
            x+="  · exact skip ⟨rfl,rfl⟩\n"
            continue
        for d,(a,b) in enumerate(dirs):
            v=a*k+b*l;lo,hi=base[d];pl,ph=cells[i][d];ql,qh=cells[j][d]
            if ph+qh<=lo+v:f,g='2','1'
            elif pl+ql>=hi+v:f,g='1','2'
            else:continue
            path=paths[d];rels=(', ex' if a else '')+(', ey' if b else '')
            x+=f'  · linarith only [hp{path}.{f},hq{path}.{f},t{path}.{g}{rels}]\n'
            break
        else:raise ValueError((i,j,k,l))
x+='\ntheorem excluded {p q w : Pt} {i j : Fin 12} (hp : Cell i p) (hq : Cell j q)'+args+' := by\n  fin_cases i\n'
x+=''.join(f'  · exact step{i} hp hq hw hk hl skip ex ey\n' for i in range(12))
x+='\n#print axioms excluded\nend\nend RisingSeamSeparation\n'
(root/'outputs'/'RisingSeamSeparation.lean').write_text(x,encoding='utf-8')
print('generated 12 enclosing cells and all 576 exact old-pair cases')
