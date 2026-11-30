import IntegerHeightSlice

/-! A common short lifted multiple for four-row height slicing.
Different factors may use different multiples of the torus step. -/
namespace FourRowCommonMultiple

open IntegerHeightSlice RefinedRowGeometry
open scoped BigOperators
noncomputable section

/-- If each real coordinate pair lifts one of the first three multiples of
the corresponding torus step, multiplying those pairs by 6/m produces a
lift of six times the whole step, with at most 36 times the squared norm. -/
theorem sixfold_lift {k : ℕ} (δ : Torus k) (v : Vectors k) (m : Fin k → ℕ)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ 3) (hv : ∀ i, project v i = m i • δ i) :
    ∃ u : Vectors k, project u = 6 • δ ∧ normSq u ≤ 36 * normSq v := by
  let b (i : Fin k) := 6 / m i
  let u : Vectors k := fun i => b i • v i
  have coeff (i : Fin k) : b i * m i = 6 ∧ b i ≤ 6 := by
    have hi := hm i
    have h : m i=1 ∨ m i=2 ∨ m i=3 := by omega
    rcases h with h | h | h <;> norm_num [b,h]
  refine ⟨u,?_,?_⟩
  · funext i
    calc
      project u i = b i • project v i := by
        apply Prod.ext <;> simp [project,u]
      _ = b i • (m i • δ i) := by rw [hv]
      _ = (6:ℕ) • δ i := by rw [← mul_nsmul,mul_comm (m i), (coeff i).1]
      _ = (6 • δ) i := rfl
  · unfold normSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (b i : ℝ) ≤ 6 := by exact_mod_cast (coeff i).2
    have hc : (b i : ℝ)^2 ≤ 36 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (b i:ℝ)+6) (sub_nonneg.mpr hi)]
    have q := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg (v i).1) (sq_nonneg (v i).2))
    change (b i • (v i).1)^2 + (b i • (v i).2)^2 ≤ _
    simp only [nsmul_eq_mul]
    nlinarith only [q]

/-- This uses the exact projected Euclidean ball of the standing integer
transfer. Strictness in the common slice is preserved. -/
theorem sixfold_in_ball {k : ℕ} (δ : Torus k) (v : Vectors k) (m : Fin k → ℕ)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ 3) (hv : ∀ i, project v i = m i • δ i)
    {width : ℝ} (hs : normSq v < 2*width) :
    6 • δ ∈ ballImage k (36*width) := by
  obtain ⟨u,hu,hn⟩ := sixfold_lift δ v m hm hv
  exact ⟨u,show normSq u < 2*(36*width) by linarith,hu⟩

#print axioms sixfold_lift
#print axioms sixfold_in_ball
end
end FourRowCommonMultiple
