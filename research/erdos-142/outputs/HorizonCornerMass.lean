import HorizonRidgeTile
import HorizonCornerCurves

/-! Area of the cropped reciprocal ridge and its three disjoint polygonal lifts. -/
namespace HorizonCornerMass
open Set MeasureTheory RefinedRowGeometry HorizonCornerBase HorizonCornerCurves
open private decode_separated from RationalTrapezoidMass
noncomputable section
set_option linter.unusedSimpArgs false

def sector : Fin 6 → ReciprocalStripArea.Cell := ![c1,c2,c3,c4,c5,c6]
def lower : Fin 6 → ℝ := ![(10682614665108933/20000000000000000000), (20658760970056469/20000000000000000000), (50543994882017601/25000000000000000000), (165131034330559001/100000000000000000000), (3939563/195312500000000000), (255683083/100000000000000000000)]
def curves : Set (ℝ × ℝ) := ⋃ i, (sector i).region
def oldWitness : Set (ℝ × ℝ) := HorizonCornerBase.witness ∪ curves

private theorem lower_le (i : Fin 6) : ENNReal.ofReal (lower i) ≤ volume (sector i).region := by
  fin_cases i <;> first | exact mass1 | exact mass2 | exact mass3 | exact mass4 | exact mass5 | exact mass6

private theorem loc (i : Fin 6) (p : Pt) (h : p ∈ (sector i).region) :
    params.tile params.scorePatch p ∧ p.1 < 1/2 ∧ p.2 < 1/2 := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> first | exact include1 x y h | exact include2 x y h |
    exact include3 x y h | exact include4 x y h | exact include5 x y h | exact include6 x y h

private theorem curve_coords (i : Fin 6) (p : Pt) (h : p ∈ (sector i).region) :
    11/38+21/380 < p.1 ∧ p.1+p.2 ≤ (1+15/19)/2 := by
  rcases p with ⟨x,y⟩
  obtain ⟨⟨hl,hr⟩,_,hi⟩ := h
  fin_cases i <;> dsimp [sector,c1,c2,c3,c4,c5,c6,ReciprocalStripArea.Cell.hi] at hl hr hi ⊢ <;>
    constructor <;> linarith

theorem old_mem {p : Pt} (hp : p ∈ oldWitness) : params.tile params.scorePatch p ∧
    (1/2<p.1 ∨ 1/2<p.2 ∨ 11/38+21/380<p.1) ∧
    (1/2<p.1 ∨ p.1+p.2≤23/19 ∨ 2999800000001/2000000000000≤2*p.1+p.2) := by
  rcases hp with hb|hc
  · exact ⟨witness_subset hb,(base_half p hb).elim Or.inl (fun y => Or.inr (Or.inl y)),base_notched p hb⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have hl := loc i p hi
    have hs := (curve_coords i p hi).2
    exact ⟨hl.1,Or.inr (Or.inr (curve_coords i p hi).1),Or.inr (Or.inl (by linarith only [hs]))⟩

private theorem ord (i j : Fin 6) (hij : i<j) : (sector i).r ≤ (sector j).l := by
  fin_cases i <;> fin_cases j <;> norm_num [sector,c1,c2,c3,c4,c5,c6,Matrix.cons_val_succ] at *

private theorem apart : Pairwise fun i j => Disjoint (sector i).region (sector j).region := by
  have aux (i j : Fin 6) (hij : i<j) : Disjoint (sector i).region (sector j).region := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h g
    exact (not_lt.mpr (h.1.2.trans (ord i j hij))) g.1.1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)

private theorem base_curves : Disjoint HorizonCornerBase.witness curves := by
  apply Set.disjoint_left.mpr
  intro p hb hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have lt := (loc i p hi).2
  exact (base_half p hb).elim (not_lt_of_ge lt.1.le) (not_lt_of_ge lt.2.le)

private def leftCell (i j : ℚ) : RationalTrapezoidMass.Cell :=
  ⟨(15/19+1/100000000+i)/2,(15/19+(2995820000019/38000000000000)/2+i)/2,-1,
    (1+15/19+1/100000000+i+j)/2,0,(1+j)/2⟩
private def rightCell (i j : ℚ) : RationalTrapezoidMass.Cell :=
  ⟨(15/19+(2995820000019/38000000000000)/2+i)/2,(15/19+21/380+i)/2,-1,
    (1+15/19+1/100000000+i+j)/2,-2,(1+2*(15/19)+2995820000019/38000000000000+2*i+j)/2⟩
def triangles : List RationalTrapezoidMass.Cell := [
  leftCell 0 0,rightCell 0 0,leftCell 0 1,rightCell 0 1,leftCell 1 0,rightCell 1 0]
def newWitness : Set Pt := RationalTrapezoidMass.window triangles
def witness : Set Pt := oldWitness ∪ newWitness
def areaFloor : ℝ := 2962808230370959/10000000000000000

theorem new_mem {p : Pt} (hp : p ∈ newWitness) :
    ∃ (w : Pt) (i j : ℤ), unitOpen w ∧ w.1 < 15/19+21/380 ∧ w.2<1 ∧
      1/100000000 < w.1+w.2-1-15/19 ∧
      (w.1-15/19)+(w.1+w.2-1-15/19)<2995820000019/38000000000000 ∧
      ((i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ p=lift w i j := by
  obtain ⟨c,hc,h⟩ := RationalTrapezoidMass.mem_window_iff.mp hp
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases h with ⟨⟨xl,xr⟩,yl,yr⟩
            norm_num [leftCell,rightCell] at xl xr yl yr
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith
  · refine ⟨(2*p.1,2*p.2),0,0,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith
  · refine ⟨(2*p.1,2*p.2-1),0,1,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith
  · refine ⟨(2*p.1-1,2*p.2),1,0,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith
  · refine ⟨(2*p.1-1,2*p.2),1,0,?_,?_,?_,?_,?_,by simp,?_⟩
    all_goals first | ext <;> simp [lift] | dsimp [unitOpen]; (repeat' constructor) <;> linarith

theorem measurable_new : MeasurableSet newWitness := RationalTrapezoidMass.measurable_window _
theorem measurable_old : MeasurableSet oldWitness :=
  HorizonCornerBase.measurable_witness.union (MeasurableSet.iUnion fun i => (sector i).meas)
theorem measurable_witness : MeasurableSet witness := measurable_old.union measurable_new

private theorem base_new : Disjoint HorizonCornerBase.witness newWitness := by
  apply Set.disjoint_left.mpr
  intro p hb hn
  obtain ⟨c,hc,cp⟩ := RationalTrapezoidMass.mem_window_iff.mp hb
  obtain ⟨t,ht,tp⟩ := RationalTrapezoidMass.mem_window_iff.mp hn
  have sep : HorizonCornerBase.cells.all (fun a => triangles.all (fun b => decide (a.separated b))) = true := by
    set_option maxRecDepth 100000 in decide +kernel
  have s := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sep c hc) t ht)
  exact Set.disjoint_left.mp (decode_separated s) cp tp

private theorem curves_new : Disjoint curves newWitness := by
  apply Set.disjoint_left.mpr
  intro p h hn
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  obtain ⟨w,i,j,hu,_,_,hv,_,tag,rfl⟩ := new_mem hn
  have hsum := (curve_coords k _ hk).2
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [lift] at hsum <;> linarith

theorem old_new : Disjoint oldWitness newWitness := Set.disjoint_union_left.mpr ⟨base_new,curves_new⟩

theorem new_mass : volume newWitness = ENNReal.ofReal (22109842006938142919998917/23104000000000000000000000000 : ℝ) := by
  have v : triangles.all (fun t => decide t.valid) = true := by decide +kernel
  have s : triangles.Pairwise RationalTrapezoidMass.Cell.separated := by decide +kernel
  have value : RationalTrapezoidMass.mass triangles = 22109842006938142919998917/23104000000000000000000000000 := by decide +kernel
  rw [newWitness,RationalTrapezoidMass.volume_window triangles
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp v c hc)) s,value]
  norm_num

theorem old_mass : ENNReal.ofReal (1476619263643119/5000000000000000 : ℝ) ≤ volume oldWitness := by
  rw [oldWitness,measure_union base_curves (MeasurableSet.iUnion fun i => (sector i).meas),
    volume_witness,curves,measure_iUnion apart (fun i => (sector i).meas),tsum_fintype]
  refine le_trans ?_ (add_le_add_right (Finset.sum_le_sum fun i _ => lower_le i) _)
  norm_num [area,Fin.sum_univ_succ,lower,Matrix.cons_val_succ,← ENNReal.ofReal_add]

theorem total_mass : ENNReal.ofReal areaFloor ≤ volume witness := by
  rw [witness,measure_union old_new measurable_new,new_mass,oldWitness,
    measure_union base_curves (MeasurableSet.iUnion fun i => (sector i).meas),
    volume_witness,curves,measure_iUnion apart (fun i => (sector i).meas),tsum_fintype]
  refine le_trans ?_ (add_le_add_left (add_le_add_right (Finset.sum_le_sum fun i _ => lower_le i) _) _)
  norm_num [areaFloor,area,Fin.sum_univ_succ,lower,Matrix.cons_val_succ,← ENNReal.ofReal_add]

theorem witness_unit {p : Pt} (hp : p ∈ witness) : unitOpen p := by
  rcases hp with h|h
  · exact params.tile_unit p (old_mem h).1
  · obtain ⟨w,i,j,hu,_,_,_,_,tag,rfl⟩ := new_mem h
    rcases hu with ⟨x,X,y,Y⟩
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [unitOpen,lift] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms witness_unit
#print axioms old_mass
#print axioms old_mem
#print axioms new_mem
#print axioms new_mass
#print axioms total_mass
end
end HorizonCornerMass
