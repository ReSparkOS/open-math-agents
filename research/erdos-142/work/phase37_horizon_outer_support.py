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
src=(root/'outputs'/'HorizonCornerCells.lean').read_text(encoding='utf-8-sig')
orig=[[F(x) for x in re.findall(r'\((-?\d+(?:/\d+)?) : ℝ\)',line)] for line in src.splitlines() if re.match(r'  \| \d+, p =>',line)]
assert len(orig)==9 and all(len(row)==8 for row in orig)
shapes=[]
for i,vals in enumerate(orig):
    hs=[v for j,(a,b) in enumerate(dirs[:4]) for v in ((a,b,vals[2*j]),(-a,-b,-vals[2*j+1]))]
    if i>=7:hs.append((1,1,F(41,50)))
    shapes.append(cut(rect(),hs))
A=F(15,19);D=F(21,380);R=F(2995820000019,38000000000000);eta=F(1,10**8)
tri=cut(rect(),[(-1,0,-A-D),(0,-1,-1),(1,1,1+A+eta),(-2,-1,-1-2*A-R)])
for i,j in [(0,0),(0,1),(1,0)]:shapes.append(scale(tri,F(1,2),(F(i,2),F(j,2))))
cells=[[proj(p,v) for v in dirs] for p in shapes]
base=[proj(cut(rect(),[(1,0,F(1,2)),(-2,-1,-2*A-R),(0,1,0),(0,-1,-F(7,50))]),v) for v in dirs]
def spec(row,seq=names,sign='≤'):
    return ' ∧ '.join(f'(({l} : ℝ) {sign} {s} ∧ {s} {sign} ({u} : ℝ))' for (l,u),s in zip(row,seq))
s='''import HorizonCornerMass
import HorizonCornerHull

/-! Exact supporting planes for every old cell after the tilted bottom cut. -/
namespace HorizonSeamSupport
open RefinedRowGeometry (Pt lift)
open HorizonCornerBase (params)

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

def Cell : Fin 12 → Pt → Prop
'''
for i,row in enumerate(cells):s+=f'  | {i},p => '+spec(row)+'\n'
s+='''
private theorem quadratic_min {a b c l r x : ℝ} (conc : a≤0) (left : l≤x) (right : x≤r)
    (hl : 0<a*l^2+b*l+c) (hr : 0<a*r^2+b*r+c) : 0<a*x^2+b*x+c := by
  by_cases h : 0≤a*(x+l)+b
  · have t := mul_nonneg (sub_nonneg.mpr left) h
    nlinarith only [t,hl]
  · have t := mul_nonpos_of_nonpos_of_nonneg conc (sub_nonneg.mpr (left.trans right))
    have g : a*(x+r)+b≤0 := by nlinarith only [t,not_le.mp h]
    have w := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr right) g
    nlinarith only [w,hr]

private theorem curve_floor (c : ReciprocalStripArea.Cell) {p : Pt} (mem : p∈c.region)
    (conc : c.m+1≤0) (den : 0<c.l+c.p)
    (l : 0<(c.m+1)*c.l^2+((c.m+1)*c.p+c.b-41/50)*c.l+(c.b-41/50)*c.p-c.g)
    (r : 0<(c.m+1)*c.r^2+((c.m+1)*c.p+c.b-41/50)*c.r+(c.b-41/50)*c.p-c.g) :
    41/50<p.1+p.2 := by
  obtain ⟨⟨xl,xr⟩,yl,_⟩ := mem
  have t := quadratic_min (a:=c.m+1) (b:=(c.m+1)*c.p+c.b-41/50) (c:=(c.b-41/50)*c.p-c.g) conc xl.le xr (by linarith only [l]) (by linarith only [r])
  have positive : 0<p.1+c.p := by linarith only [xl,den]
  have div : c.g/(p.1+c.p)<(c.m+1)*p.1+c.b-41/50 := (div_lt_iff₀ positive).2 (by nlinarith only [t])
  change c.m*p.1+c.b-c.g/(p.1+c.p)<p.2 at yl
  linarith only [yl,div]

private theorem low_or {p : Pt} (hp : p∈HorizonCornerMass.oldWitness) :
    1/2<p.1 ∨ 1/2<p.2 ∨ 41/50<p.1+p.2 := by
  rcases hp with hb|hc
  · rcases HorizonCornerBase.base_half p hb with x|y
    · exact Or.inl x
    · exact Or.inr (Or.inl y)
  · apply Or.inr ∘ Or.inr
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
    apply curve_floor (HorizonCornerMass.sector i) hi
    all_goals fin_cases i <;>
      norm_num [HorizonCornerMass.sector,HorizonCornerCurves.c1,HorizonCornerCurves.c2,
        HorizonCornerCurves.c3,HorizonCornerCurves.c4,HorizonCornerCurves.c5,HorizonCornerCurves.c6]

theorem covered {p : Pt} (hp : p∈HorizonCornerMass.witness) :
    ∃ i, Cell i p := by
  rcases hp with h|h
  · obtain ⟨i,hi⟩ := HorizonCornerGeometry.old_covered (HorizonCornerMass.old_mem h)
    have low := low_or h
    fin_cases i
'''
for i in range(9):
    s+=f'    · refine ⟨{i},?_⟩\n      change HorizonCornerCells.OldHull {i} p at hi\n      rcases hi with ⟨⟨x,X⟩,⟨y,Y⟩,⟨z,Z⟩,f,F⟩\n'
    if i>=7:
        s+='      have q : (41/50:ℝ)<p.1+p.2 := by rcases low with a|a|a <;> linarith only [a,X,Y]\n'
    s+='      dsimp [Cell]; repeat\' apply And.intro\n      all_goals linarith only [x,X,y,Y,z,Z,f,F'+(',q' if i>=7 else '')+']\n'
s+='''
  · obtain ⟨w,i,j,ht,tg,rfl⟩ := HorizonCornerFrame.patch_of_raw (HorizonCornerMass.new_mem h)
    obtain ⟨hu,wx,wy,wl,wr⟩ := ht
    rcases tg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
'''
for i in range(9,12):
    s+=f'    · refine ⟨{i},?_⟩\n      dsimp [HorizonCornerFrame.A,HorizonCornerFrame.η,HorizonCornerFrame.cap,HorizonCornerFrame.level,HorizonCornerFrame.D] at wx wy wl wr\n      norm_num [Cell,lift]\n      repeat\' apply And.intro\n      all_goals linarith only [wx,wy,wl,wr]\n'
s+='\n#print axioms covered\nend\nend HorizonSeamSupport\n'
(root/'outputs'/'HorizonSeamSupport.lean').write_text(s,encoding='utf-8')
x='''import HorizonSeamSupport

/-! Exact modular exclusion for sums of two clipped old points. -/
namespace HorizonSeamSeparation
open RefinedRowGeometry (Pt)
open HorizonSeamSupport (Cell)
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def Base (w : Pt) := 1/2<w.1 ∧ 2*w.1+w.2<62995820000019/38000000000000 ∧ 0<w.2 ∧ w.2<7/50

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
x+='\n#print axioms excluded\nend\nend HorizonSeamSeparation\n'
(root/'outputs'/'HorizonSeamSeparation.lean').write_text(x,encoding='utf-8')
print('generated 12 enclosing cells and all 576 exact old-pair cases')

# The finite support table and its curved-floor certificate need no inner hull tactic.
# Keep the independent finite separation build available before assembling old coverage.
sup=root/'outputs'/'HorizonSeamSupport.lean'
low,upper=sup.read_text(encoding='utf-8').split('theorem covered',1)
low=low.replace('import HorizonCornerHull','').replace('private theorem low_or','theorem low_or')
(root/'outputs'/'HorizonSeamFloors.lean').write_text(low+'\n#print axioms low_or\nend\nend HorizonSeamSupport\n',encoding='utf-8')
sup.write_text('import HorizonSeamFloors\nimport HorizonCornerHull\n\nnamespace HorizonSeamSupport\nopen RefinedRowGeometry (Pt lift)\nnoncomputable section\nset_option maxHeartbeats 3000000\n\ntheorem covered'+upper,encoding='utf-8')
sep=root/'outputs'/'HorizonSeamSeparation.lean'
sep.write_text(sep.read_text(encoding='utf-8').replace('import HorizonSeamSupport','import HorizonSeamFloors'),encoding='utf-8')
