import RetunedRidgeCurves
import RetunedRidgeCoefficient
import RidgeTile

/-! An integer Roth bound from 17 affine trapezoids and seven reciprocal sectors. -/
namespace RetunedRidgeHeadline
open Set MeasureTheory Real Filter ReciprocalStripArea RetunedRidgeCurves RetunedRidgeBase
open RetunedRidgeCoefficient
noncomputable section
set_option linter.unusedSimpArgs false

def sector : Fin 7 → Cell := ![c0,c1,c2,c3,c4,c5,c6]
def lower : Fin 7 → ℝ := ![(0),(7326930579951/25000000000000000),(109982868489161/50000000000000000),(147404923740851/100000000000000000),(2610821324317/1250000000000000),(24707963836213/100000000000000000),(792901823017/25000000000000000)]
def curves : Set (ℝ × ℝ) := ⋃ i, (sector i).region

private theorem lower_le (i : Fin 7) :
    ENNReal.ofReal (lower i) ≤ volume (sector i).region := by
  fin_cases i <;> first | exact mass0 | exact mass1 | exact mass2 | exact mass3 | exact mass4 | exact mass5 | exact mass6

private theorem locations (i : Fin 7) (p : ℝ × ℝ) (hp : p ∈ (sector i).region) :
    params.tile params.scorePatch p ∧ p.1<1/2 ∧ p.2<1/2 := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> first | exact include0 x y hp | exact include1 x y hp | exact include2 x y hp | exact include3 x y hp | exact include4 x y hp | exact include5 x y hp | exact include6 x y hp

private theorem order (i j : Fin 7) (hij : i<j) : (sector i).r ≤ (sector j).l := by
  fin_cases i <;> fin_cases j <;> norm_num [sector,c0,c1,c2,c3,c4,c5,c6,Matrix.cons_val_succ] at *

private theorem separate : Pairwise fun i j => Disjoint (sector i).region (sector j).region := by
  have aux (i j : Fin 7) (hij : i<j) : Disjoint (sector i).region (sector j).region := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h g
    exact (not_lt.mpr (h.1.2.trans (order i j hij))) g.1.1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)

private theorem base_disjoint : Disjoint witness curves := by
  apply Set.disjoint_left.mpr
  intro p hp hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have both := (locations i p hi).2
  exact (base_half p hp).elim (not_lt_of_ge both.1.le) (not_lt_of_ge both.2.le)

theorem total_mass : areaFloor ≤ volume.real {p | params.tile params.scorePatch p} := by
  let T : Set (ℝ × ℝ) := {p | params.tile params.scorePatch p}
  have mcurves : MeasurableSet curves := MeasurableSet.iUnion fun i => (sector i).meas
  have inclusion : witness ∪ curves ⊆ T := by
    intro p h
    rcases h with h|h
    · exact witness_subset h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact (locations i p hi).1
  have union_mass : volume (witness ∪ curves) =
      ENNReal.ofReal area + ∑ i, volume (sector i).region := by
    rw [measure_union base_disjoint mcurves,volume_witness,curves,
      measure_iUnion separate (fun i => (sector i).meas),tsum_fintype]
  have bound : ENNReal.ofReal areaFloor ≤ volume T := by
    refine le_trans ?_ (measure_mono inclusion)
    rw [union_mass]
    refine le_trans ?_ (add_le_add_right (Finset.sum_le_sum fun i _ => lower_le i) _)
    norm_num [areaFloor,area,Fin.sum_univ_succ,lower,Matrix.cons_val_succ,← ENNReal.ofReal_add]
  have unit : T ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
    intro p h
    obtain ⟨x,X,y,Y⟩ := RidgeParameters.Data.tile_unit p h
    exact ⟨⟨x.le,y.le⟩,⟨X.le,Y.le⟩⟩
  have finite : volume T ≠ ⊤ := ((measure_mono unit).trans_lt isCompact_Icc.measure_lt_top).ne
  have out := ENNReal.toReal_mono finite bound
  simpa [measureReal_def,T,ENNReal.toReal_ofReal (show 0≤areaFloor by norm_num [areaFloor])] using out

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N : ℝ)*(2 : ℝ)^(-2.646363543977*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient areaFloor
  have h := params.transfer (θ:=areaFloor) (by norm_num [areaFloor]) (by norm_num [areaFloor])
    total_mass (bound-c) (sub_pos.mpr coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(bound-c))*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) at h
  rw [show c+(bound-c)=bound by ring] at h
  exact h

#print axioms total_mass
#print axioms explicit_integer_lower_bound
end
end RetunedRidgeHeadline

