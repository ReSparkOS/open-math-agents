import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Logarithmic index of the coordinate subgroup proposed in board review 0307.
Only distinct positive integer moduli are needed for this lower bound. -/

namespace CubicSiftSubgroupDensityAudit
open scoped BigOperators

/-- At most m distinct nonnegative integer moduli are strictly below m. -/
theorem index_log_lower (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hS : ∀ t ∈ S, 1 ≤ t) :
    ((S.card : ℝ) - m) * Real.log m ≤ ∑ t ∈ S, Real.log (t:ℝ) := by
  classical
  let small := S.filter (fun t => t < m)
  let large := S.filter (fun t => ¬ t < m)
  have hs : small.card ≤ m := by
    have h : small ⊆ Finset.range m := fun t ht =>
      Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    simpa using Finset.card_le_card h
  have total : small.card + large.card = S.card :=
    S.card_filter_add_card_filter_not (fun t => t < m)
  have hcount : (S.card : ℝ) - m ≤ large.card := by
    exact_mod_cast (show (S.card:ℤ)-(m:ℤ) ≤ (large.card:ℤ) by omega)
  have hlog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have allpos (t : ℕ) (ht : t ∈ S) : 0 ≤ Real.log (t:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hS t ht)
  calc
    _ ≤ (large.card:ℝ) * Real.log m := mul_le_mul_of_nonneg_right hcount hlog
    _ = ∑ _t ∈ large, Real.log (m:ℝ) := by simp
    _ ≤ ∑ t ∈ large, Real.log (t:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
        (by exact_mod_cast le_of_not_gt (Finset.mem_filter.mp ht).2)
    _ ≤ _ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t ht _ => allpos t ht)

/-- The proposed codimension forces a logarithmic index larger than C m²
for every fixed C, uniformly in the choice of pairwise distinct moduli. -/
theorem exceeds_every_quadratic (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ S : Finset ℕ, (∀ t ∈ S, 1 ≤ t) →
      (m:ℝ)^2 ≤ 500 * S.card →
      C*(m:ℝ)^2 < ∑ t ∈ S, Real.log (t:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1000 (Real.exp (1000*C)))
  refine ⟨M, ?_⟩
  intro m hm S hS hsize
  have hb : max 1000 (Real.exp (1000*C)) < (m:ℝ) :=
    hM.trans_le (by exact_mod_cast hm)
  have hm' := (le_max_left _ _).trans_lt hb
  have he := (le_max_right _ _).trans_lt hb
  have hmp : 0 < (m:ℝ) := by linarith
  have hl : 1000*C < Real.log (m:ℝ) := (Real.lt_log_iff_exp_lt hmp).mpr he
  have diff : (m:ℝ)^2/1000 ≤ (S.card:ℝ)-m := by
    nlinarith [mul_nonneg hmp.le (sub_nonneg.mpr hm'.le)]
  calc
    C*(m:ℝ)^2 = ((m:ℝ)^2/1000)*(1000*C) := by ring
    _ < ((m:ℝ)^2/1000)*Real.log m := mul_lt_mul_of_pos_left hl (by positivity)
    _ ≤ ((S.card:ℝ)-m)*Real.log m :=
      mul_le_mul_of_nonneg_right diff (by linarith)
    _ ≤ _ := index_log_lower S m (by exact_mod_cast (show (1:ℝ) ≤ m by linarith)) hS

#print axioms index_log_lower
#print axioms exceeds_every_quadratic

theorem minimum_gain_gap :
    Real.log ((1-1/(2:ℝ)^10)*(1+1/(2:ℝ)^7)) < 1/125 := by
  apply (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt
  norm_num

#print axioms minimum_gain_gap

end CubicSiftSubgroupDensityAudit
