import HorizonCornerMass

/-! A finite area certificate for the tilted seam. The three new tags have
a sloping boundary for the third tag. The survivor cutoff is strict. -/
namespace HorizonSeamMass
open Set MeasureTheory RefinedRowGeometry
noncomputable section

def oldWitness : Set Pt := {p | p ∈ HorizonCornerMass.witness ∧ (13/50)*(p.1-191/300) < p.2}

theorem old_mem {p : Pt} (hp : p ∈ oldWitness) :
    p ∈ HorizonCornerMass.witness ∧ (13/50)*(p.1-191/300) < p.2 := hp

theorem measurable_old : MeasurableSet oldWitness := by
  change MeasurableSet (HorizonCornerMass.witness ∩ {p : Pt | (13/50)*(p.1-191/300) < p.2})
  apply HorizonCornerMass.measurable_witness.inter
  exact measurableSet_lt (f := fun p : Pt => (13/50)*(p.1-191/300)) (g := fun p : Pt => p.2)
    (by fun_prop) (by fun_prop)

private def cutCell := RationalTrapezoidMass.Cell.mk (191/300) (1) (0) (0) (26000000000000001/100000000000000000) (-1655333333333333397/10000000000000000000)
private def cutCover : Set Pt := RationalTrapezoidMass.window [cutCell]

private theorem cut_mass : volume cutCover = ENNReal.ofReal (34322888888888890209/2000000000000000000000 : ℝ) := by
  have hv : [cutCell].all (fun v => decide v.valid) = true := by decide +kernel
  have sep : [cutCell].Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass [cutCell] = 34322888888888890209/2000000000000000000000 := by decide +kernel
  rw [cutCover,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

private theorem old_or_cut : HorizonCornerMass.witness ⊆ oldWitness ∪ cutCover := by
  intro p hp
  by_cases h : (13/50)*(p.1-191/300) < p.2
  · exact Or.inl ⟨hp,h⟩
  · right
    have pos : unitOpen p := HorizonCornerMass.witness_unit hp
    rcases pos with ⟨_,hx,hy,_⟩
    have lo : 191/300 < p.1 := by linarith
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨cutCell,by simp,?_⟩
    rcases p with ⟨x,y⟩
    norm_num [cutCell,RationalTrapezoidMass.Cell.contains]
    exact ⟨⟨lo,hx⟩,hy,by linarith⟩

theorem old_mass : ENNReal.ofReal ((2962808230370959/10000000000000000:ℝ)-34322888888888890209/2000000000000000000000) ≤ volume oldWitness := by
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (34322888888888890209/2000000000000000000000:ℝ)) ENNReal.ofReal_ne_top).mp
  have hh := HorizonCornerMass.total_mass.trans (measure_mono old_or_cut)
  have hle := hh.trans (measure_union_le oldWitness cutCover)
  rw [cut_mass] at hle
  calc
    _ = ENNReal.ofReal HorizonCornerMass.areaFloor := by
      norm_num [HorizonCornerMass.areaFloor,← ENNReal.ofReal_add]
    _ ≤ _ := hle

def cells : List RationalTrapezoidMass.Cell := [
  RationalTrapezoidMass.Cell.mk (1/4) (197089060000057/515280000000000) (0) (1/200000000) (13/50) (-533/15000),
  RationalTrapezoidMass.Cell.mk (197089060000057/515280000000000) (62995819620019/152000000000000) (0) (1/200000000) (-2) (62995820000019/76000000000000),
  RationalTrapezoidMass.Cell.mk (3/4) (454729060000057/515280000000000) (0) (100000001/200000000) (13/50) (5017/15000),
  RationalTrapezoidMass.Cell.mk (454729060000057/515280000000000) (138995819620019/152000000000000) (0) (100000001/200000000) (-2) (176995820000019/76000000000000),
  RationalTrapezoidMass.Cell.mk (257762380000171/924000000000000) (974836960000741/2964000000000000) (-741/1000) (2974836980000741/4000000000000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (974836960000741/2964000000000000) (197089060000057/515280000000000) (0) (100000001/200000000) (13/50) (6967/15000),
  RationalTrapezoidMass.Cell.mk (197089060000057/515280000000000) (62995819620019/152000000000000) (0) (100000001/200000000) (-2) (100995820000019/76000000000000)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 298854860472607/1000000000000000

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

theorem new_mass : volume newWitness = ENNReal.ofReal (5802296989257764873023130868656027/294003309600000000000000000000000000 : ℝ) := by
  have hv : cells.all (fun v => decide v.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass cells = 5802296989257764873023130868656027/294003309600000000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

theorem new_mem {p : Pt} (hp : p ∈ newWitness) : ∃ (w : Pt) (i j : ℤ),
    (1/2<w.1 ∧ 2*w.1+w.2<2*(62995820000019/76000000000000) ∧ (1/100000000:ℝ)<w.2 ∧ w.2<(13/50)*(1+w.1-2*(191/300))) ∧
    ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ (741/1000)*(2*(62995820000019/76000000000000)-1-w.1)<w.2)) ∧ p=lift w i j := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hp with ⟨⟨xl,xr⟩,lo,hi⟩
            norm_num at xl xr lo hi
  · refine ⟨(2*p.1,2*p.2),0,0,?_,by simp,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2),0,0,?_,by simp,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,by simp,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1-1,2*p.2-1),1,1,?_,by simp,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,by right; right; refine ⟨rfl,rfl,?_⟩; dsimp; linarith,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,by right; right; refine ⟨rfl,rfl,?_⟩; dsimp; linarith,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,by right; right; refine ⟨rfl,rfl,?_⟩; dsimp; linarith,?_⟩
    · dsimp; (repeat' constructor) <;> linarith
    · ext <;> simp [lift]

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
end HorizonSeamMass
