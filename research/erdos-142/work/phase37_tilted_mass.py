"""Generate fixed positive-trim seam polygons and their Lean area proof."""
from fractions import Fraction as F
from pathlib import Path
from phase19_shifted_area import axis_strips
from torus_polygons import scale, rect, cut, area

a,b,c,t,eta=F(1,2),F(79,100),F(129,200),F(1,25),F(1,10**8)
oldfloor=F('0.2971430496001119')
out=Path(__file__).resolve().parents[1]/'outputs'

def num(x):return f'({x})'
def row(cell):return 'RationalTrapezoidMass.Cell.mk '+' '.join(map(num,cell))
tags=[(0,0),(1,1),(0,1)]
pieces=[]
for i,j in tags:
    lo=2*b-1 if (i,j)==(0,1) else a
    pp=cut(rect(lo,b,eta,1),[(-2,-1,-2*b),(t,-1,t*(2*c-1))])
    pieces+= [(i,j,cell) for cell in axis_strips(scale(pp,F(1,2),(F(i,2),F(j,2))))]
assert len(pieces)==6
extra=sum((r-l)*((M-m)*(r+l)/2+B-v) for i,j,(l,r,m,v,M,B) in pieces)
t1=t+F(1,10**17)
removed=t1*(1-c)**2/2
floor=F(((oldfloor+extra-removed)*10**16).__floor__(),10**16)
assert floor==F('0.2974375182133472')
src="""import JointCornerHeadline

/-! A finite area certificate for the tilted seam. The three new tags have
different horizontal supports. The survivor cutoff is strict. -/
namespace TiltedSeamMass
open Set MeasureTheory RefinedRowGeometry
noncomputable section

def oldWitness : Set Pt := {p | p ∈ JointCornerMass.witness ∧ (p.1-129/200)/25 < p.2}

theorem old_mem {p : Pt} (hp : p ∈ oldWitness) :
    p ∈ JointCornerMass.witness ∧ (p.1-129/200)/25 < p.2 := hp

theorem measurable_old : MeasurableSet oldWitness := by
  change MeasurableSet (JointCornerMass.witness ∩ {p : Pt | (p.1-129/200)/25 < p.2})
  apply JointCornerMass.measurable_witness.inter
  exact measurableSet_lt (f := fun p : Pt => (p.1-129/200)/25) (g := fun p : Pt => p.2)
    (by fun_prop) (by fun_prop)

"""
src+=f"""private def cutCell := {row((c,F(1),F(0),F(0),t1,-c*t1))}
private def cutCover : Set Pt := RationalTrapezoidMass.window [cutCell]

private theorem cut_mass : volume cutCover = ENNReal.ofReal ({removed} : ℝ) := by
  have hv : [cutCell].all (fun v => decide v.valid) = true := by decide +kernel
  have sep : [cutCell].Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass [cutCell] = {removed} := by decide +kernel
  rw [cutCover,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

private theorem old_or_cut : JointCornerMass.witness ⊆ oldWitness ∪ cutCover := by
  intro p hp
  by_cases h : (p.1-129/200)/25 < p.2
  · exact Or.inl ⟨hp,h⟩
  · right
    have pos : unitOpen p := hp.elim (JointCornerHeadline.geometry.old_unit p)
      (JointCornerHeadline.geometry.patch_unit p)
    rcases pos with ⟨_,hx,hy,_⟩
    have lo : 129/200 < p.1 := by linarith
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨cutCell,by simp,?_⟩
    rcases p with ⟨x,y⟩
    norm_num [cutCell,RationalTrapezoidMass.Cell.contains]
    exact ⟨⟨lo,hx⟩,hy,by linarith⟩

theorem old_mass : ENNReal.ofReal (({oldfloor}:ℝ)-{removed}) ≤ volume oldWitness := by
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal ({removed}:ℝ)) ENNReal.ofReal_ne_top).mp
  have hh := JointCornerMass.total_mass.trans (measure_mono old_or_cut)
  have hle := hh.trans (measure_union_le oldWitness cutCover)
  rw [cut_mass] at hle
  calc
    _ = ENNReal.ofReal JointCornerMass.areaFloor := by
      norm_num [JointCornerMass.areaFloor,← ENNReal.ofReal_add]
    _ ≤ _ := hle

def cells : List RationalTrapezoidMass.Cell := [
"""
src+=',\n'.join('  '+row(cell) for _,_,cell in pieces)+']\n'
src+=f"""
def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := {floor}

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

theorem new_mass : volume newWitness = ENNReal.ofReal ({extra} : ℝ) := by
  have hv : cells.all (fun v => decide v.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass cells = {extra} := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

theorem new_mem {{p : Pt}} (hp : p ∈ newWitness) : ∃ (w : Pt) (i j : ℤ),
    (1/2<w.1 ∧ 2*w.1+w.2<79/50 ∧ (1/100000000:ℝ)<w.2 ∧ w.2<(1+w.1-129/100)/25) ∧
    ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ 29/50<w.1)) ∧ p=lift w i j := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
"""
for i,j,_ in pieces:
    x='2*p.1'+('-1' if i else '')
    y='2*p.2'+('-1' if j else '')
    tg='by simp' if (i,j)!=(0,1) else 'by right; right; refine ⟨rfl,rfl,?_⟩; dsimp; linarith'
    src+=f"""  · refine ⟨({x},{y}),{i},{j},?_,{tg},?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
"""
src+=f"""
theorem total_mass (sep : Disjoint oldWitness newWitness) :
    ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union sep measurable_new,new_mass]
  refine le_trans ?_ (add_le_add_left old_mass _)
  norm_num [areaFloor,← ENNReal.ofReal_add]

#print axioms old_mass
#print axioms new_mem
#print axioms new_mass
#print axioms total_mass
end
end TiltedSeamMass
"""
(out/'TiltedSeamMass.lean').write_text(src,encoding='utf-8')
print('cropped upper',removed,'three-tag lower',extra,'areaFloor',floor)
