import JointCornerHeadline

/-! A finite area certificate for the tilted seam. The three new tags have
a sloping boundary for the third tag. The survivor cutoff is strict. -/
namespace RisingSeamMass
open Set MeasureTheory RefinedRowGeometry
noncomputable section

def oldWitness : Set Pt := {p | p ∈ JointCornerMass.witness ∧ (5/37)*(p.1-293/457) < p.2}

theorem old_mem {p : Pt} (hp : p ∈ oldWitness) :
    p ∈ JointCornerMass.witness ∧ (5/37)*(p.1-293/457) < p.2 := hp

theorem measurable_old : MeasurableSet oldWitness := by
  change MeasurableSet (JointCornerMass.witness ∩ {p : Pt | (5/37)*(p.1-293/457) < p.2})
  apply JointCornerMass.measurable_witness.inter
  exact measurableSet_lt (f := fun p : Pt => (5/37)*(p.1-293/457)) (g := fun p : Pt => p.2)
    (by fun_prop) (by fun_prop)

private def cutCell := RationalTrapezoidMass.Cell.mk (293/457) (1) (0) (0) (500000000000000037/3700000000000000000) (-146500000000000010841/1690900000000000000000)
private def cutCover : Set Pt := RationalTrapezoidMass.window [cutCell]

private theorem cut_mass : volume cutCover = ENNReal.ofReal (840500000000000062197/96592662500000000000000 : ℝ) := by
  have hv : [cutCell].all (fun v => decide v.valid) = true := by decide +kernel
  have sep : [cutCell].Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass [cutCell] = 840500000000000062197/96592662500000000000000 := by decide +kernel
  rw [cutCover,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

private theorem old_or_cut : JointCornerMass.witness ⊆ oldWitness ∪ cutCover := by
  intro p hp
  by_cases h : (5/37)*(p.1-293/457) < p.2
  · exact Or.inl ⟨hp,h⟩
  · right
    have pos : unitOpen p := hp.elim (JointCornerHeadline.geometry.old_unit p)
      (JointCornerHeadline.geometry.patch_unit p)
    rcases pos with ⟨_,hx,hy,_⟩
    have lo : 293/457 < p.1 := by linarith
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨cutCell,by simp,?_⟩
    rcases p with ⟨x,y⟩
    norm_num [cutCell,RationalTrapezoidMass.Cell.contains]
    exact ⟨⟨lo,hx⟩,hy,by linarith⟩

theorem old_mass : ENNReal.ofReal ((2971430496001119/10000000000000000:ℝ)-840500000000000062197/96592662500000000000000) ≤ volume oldWitness := by
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (840500000000000062197/96592662500000000000000:ℝ)) ENNReal.ofReal_ne_top).mp
  have hh := JointCornerMass.total_mass.trans (measure_mono old_or_cut)
  have hle := hh.trans (measure_union_le oldWitness cutCover)
  rw [cut_mass] at hle
  calc
    _ = ENNReal.ofReal JointCornerMass.areaFloor := by
      norm_num [JointCornerMass.areaFloor,← ENNReal.ofReal_add]
    _ ≤ _ := hle

def cells : List RationalTrapezoidMass.Cell := [
  RationalTrapezoidMass.Cell.mk (1/4) (74831992967522962743271/196114239828000000000000) (0) (1/200000000) (5/37) (-645/33818),
  RationalTrapezoidMass.Cell.mk (74831992967522962743271/196114239828000000000000) (4321967472840978019/10864152000000000000) (0) (1/200000000) (-2) (4321967500001358019/5432076000000000000),
  RationalTrapezoidMass.Cell.mk (3/4) (172889112881522962743271/196114239828000000000000) (0) (100000001/200000000) (5/37) (13979/33818),
  RationalTrapezoidMass.Cell.mk (172889112881522962743271/196114239828000000000000) (9754043472840978019/10864152000000000000) (0) (100000001/200000000) (-2) (12470081500001358019/5432076000000000000),
  RationalTrapezoidMass.Cell.mk (28030584170522962743271/98057119914000000000000) (1605929486421168019/5432076000000000000) (-2) (2963948500001358019/2716038000000000000) (5/37) (8132/16909),
  RationalTrapezoidMass.Cell.mk (1605929486421168019/5432076000000000000) (74831992967522962743271/196114239828000000000000) (0) (100000001/200000000) (5/37) (8132/16909),
  RationalTrapezoidMass.Cell.mk (74831992967522962743271/196114239828000000000000) (4321967472840978019/10864152000000000000) (0) (100000001/200000000) (-2) (7038005500001358019/5432076000000000000)]

def newWitness : Set Pt := RationalTrapezoidMass.window cells
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 2978391559961351/10000000000000000

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

theorem new_mass : volume newWitness = ENNReal.ofReal (135425243511398388369833363087331885183175907/14410627011064599031641600000000000000000000000 : ℝ) := by
  have hv : cells.all (fun v => decide v.valid) = true := by decide +kernel
  have sep : cells.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have eq : RationalTrapezoidMass.mass cells = 135425243511398388369833363087331885183175907/14410627011064599031641600000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window _ (fun v h =>
    of_decide_eq_true (List.all_eq_true.mp hv v h)) sep,eq]
  norm_num

theorem new_mem {p : Pt} (hp : p ∈ newWitness) : ∃ (w : Pt) (i j : ℤ),
    (1/2<w.1 ∧ 2*w.1+w.2<2*(4321967500001358019/5432076000000000000) ∧ (1/100000000:ℝ)<w.2 ∧ w.2<(5/37)*(1+w.1-2*(293/457))) ∧
    ((i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=0 ∧ j=1 ∧ 4*(4321967500001358019/5432076000000000000)-2<2*w.1+w.2)) ∧ p=lift w i j := by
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
end RisingSeamMass
