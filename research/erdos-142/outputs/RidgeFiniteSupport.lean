import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Weight amplification and translation counting for finite ridge certificates.
The geometric construction of the finite list is supplied separately. -/
namespace RidgeFiniteSupport
open MeasureTheory

/-- In a parity-adjusted bisection, the new point and an endpoint have their
ordinary midpoint on the grid. This also propagates the exact affine weights
in the bound, when the two endpoint clusters have different ceilings. -/
theorem bisect_bound (x y z u a b side : ℝ)
    (mid : 2*z ≤ x+y) (previous : x ≤ (1-u)*a+u*b)
    (endpoint : y ≤ (1-side)*a+side*b) :
    z ≤ (1-(u+side)/2)*a+((u+side)/2)*b := by
  linarith only [mid, previous, endpoint]

/-- Heights here have already been shifted by the common anchor ceiling.
The far cluster has at most half the following top cluster's ceiling. -/
theorem advance (old top far middle u : ℝ) (lower : 0 ≤ old)
    (mixed : 2*old ≤ middle) (convex : middle ≤ (1-u)*top+u*far)
    (farRow : 2*far ≤ top) (ul : 3/5 ≤ u) (uh : u ≤ 1) :
    (20/7)*old ≤ top := by
  have u0 : 0 ≤ u := by linarith only [ul]
  have h := mul_le_mul_of_nonneg_left farRow u0
  have inc : 2*old ≤ (1-u/2)*top := by linarith only [mixed,convex,h]
  have pos : 0 ≤ top := by
    by_contra! neg
    have bad := mul_neg_of_pos_of_neg (show 0 < 1-u/2 by linarith only [uh]) neg
    linarith only [bad,inc,lower]
  have margin := mul_nonneg (sub_nonneg.mpr ul) pos
  linarith only [margin,inc]

theorem cap (n : ℕ) (top : ℕ → ℝ) (B c : ℝ) (hc : 0 ≤ c)
    (start : c ≤ top 0) (stop : top n ≤ B)
    (step : ∀ j < n, 0 ≤ top j → (20/7)*top j ≤ top (j+1)) :
    (20/7)^n*c ≤ B := by
  have loop (j : ℕ) (room : j ≤ n) : (20/7)^j*c ≤ top j := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have prev := ih (by omega)
      have pos := (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤20/7) j) hc).trans prev
      have next := step j (by omega) pos
      rw [pow_succ]
      linarith only [next,prev]
  exact (loop n le_rfl).trans stop

/-- A positive rational dual can be replayed over the reals. The certificate
need not cancel every site exactly: only the sum of positive loads costs cap. -/
theorem dual_certificate {r s : ℕ} (w gain : Fin r → ℝ)
    (coeff : Fin r → Fin s → ℝ) (h : Fin s → ℝ) (B : ℝ)
    (weights : ∀ i, 0 ≤ w i) (bounds : ∀ j, 0 ≤ h j ∧ h j ≤ B)
    (rows : ∀ i, gain i ≤ ∑ j, coeff i j*h j) :
    ∑ i, w i*gain i ≤ (∑ j, max (∑ i, w i*coeff i j) 0)*B := by
  calc
    _ ≤ ∑ i, w i*(∑ j, coeff i j*h j) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rows i) (weights i)
    _ = ∑ j, (∑ i, w i*coeff i j)*h j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (bounds j).1).trans
        (mul_le_mul_of_nonneg_left (bounds j).2 (le_max_right _ _))

/-- If every translation in U hits a deleted set D at a listed site, the
translation window costs at least its measure divided by the list size. -/
theorem translation_cost {m : ℕ} (p : Fin m → ℝ × ℝ) (U D : Set (ℝ × ℝ))
    (meas : MeasurableSet D)
    (hit : ∀ t ∈ U, ∃ i, p i+t ∈ D) :
    volume U ≤ (m:ENNReal)*volume D := by
  have sub : U ⊆ ⋃ i, (fun t => p i+t) ⁻¹' D := by
    intro t ht
    obtain ⟨i,hi⟩ := hit t ht
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  apply (measure_mono sub).trans
  calc
    _ ≤ ∑ i : Fin m, volume ((fun t => p i+t) ⁻¹' D) :=
      measure_iUnion_fintype_le volume _
    _ = ∑ _ : Fin m, volume D := by
      apply Finset.sum_congr rfl
      intro i hi
      have shift := (measurePreserving_add_left (volume : Measure ℝ) (p i).1).prod
        (measurePreserving_add_left (volume : Measure ℝ) (p i).2)
      exact shift.measure_preimage meas.nullMeasurableSet
    _ = _ := by simp [nsmul_eq_mul]

#print axioms bisect_bound
#print axioms advance
#print axioms cap
#print axioms dual_certificate
#print axioms translation_cost
end RidgeFiniteSupport
