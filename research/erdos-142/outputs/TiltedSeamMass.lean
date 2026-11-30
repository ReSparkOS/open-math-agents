import JointCornerHeadline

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

private def cutCell := RationalTrapezoidMass.Cell.mk (129/200) (1) (0) (0) (4000000000000001/100000000000000000) (-516000000000000129/20000000000000000000)
private def cutCover : Set Pt := RationalTrapezoidMass.window [cutCell]

private theorem cut_mass : volume cutCover = ENNReal.ofReal (20164000000000005041/8000000000000000000000 : ℝ) := by
  have hv : [cutCell].all (fun v => decide v.valid) = true := by decide +kernel
  have sep : [cutCell].Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass [cutCell] = 20164000000000005041/8000000000000000000000 := by decide +kernel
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

theorem old_mass : ENNReal.ofReal ((2971430496001119/10000000000000000:ℝ)-20164000000000005041/8000000000000000000000) ≤ volume oldWitness := by
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (20164000000000005041/8000000000000000000000:ℝ)) ENNReal.ofReal_ne_top).mp
  have hh := JointCornerMass.total_mass.trans (measure_mono old_or_cut)
  have hle := hh.trans (measure_union_le oldWitness cutCover)
  rw [cut_mass] at hle
  calc
    _ = ENNReal.ofReal JointCornerMass.areaFloor := by
      norm_num [JointCornerMass.areaFloor,← ENNReal.ofReal_add]
    _ ≤ _ := hle

def cells : List RationalTrapezoidMass.Cell := [
  RationalTrapezoidMass.Cell.mk (1/4) (3979/10200) (0) (1/200000000) (1/25) (-29/5000),
  RationalTrapezoidMass.Cell.mk (3979/10200) (157999999/400000000) (0) (1/200000000) (-2) (79/100),
  RationalTrapezoidMass.Cell.mk (3/4) (9079/10200) (0) (100000001/200000000) (1/25) (2371/5000),
  RationalTrapezoidMass.Cell.mk (9079/10200) (357999999/400000000) (0) (100000001/200000000) (-2) (229/100),
  RationalTrapezoidMass.Cell.mk (29/100) (3979/10200) (0) (100000001/200000000) (1/25) (2471/5000),
  RationalTrapezoidMass.Cell.mk (3979/10200) (157999999/400000000) (0) (100000001/200000000) (-2) (129/100)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 92949224441671/312500000000000

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

theorem new_mass : volume newWitness = ENNReal.ofReal (7656714628000051/2720000000000000000 : ℝ) := by
  have hv : cells.all (fun v => decide v.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass cells = 7656714628000051/2720000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

theorem new_mem {p : Pt} (hp : p ∈ newWitness) : ∃ (w : Pt) (i j : ℤ),
    (1/2<w.1 ∧ 2*w.1+w.2<79/50 ∧ (1/100000000:ℝ)<w.2 ∧ w.2<(1+w.1-129/100)/25) ∧
    ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ 29/50<w.1)) ∧ p=lift w i j := by
  obtain ⟨cell,hcell,hp⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with rfl|rfl|rfl|rfl|rfl|rfl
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
