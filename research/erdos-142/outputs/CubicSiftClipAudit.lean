import Mathlib.Tactic

/-! A two-sided comparison for correlation after clipping a nonnegative weight. -/

namespace CubicSiftClipAudit
open scoped BigOperators

private lemma loss {T a : ℝ} (ha : 0 ≤ a) :
    T * (a - min a T) ≤ a^2 := by
  rcases le_total a T with h | h
  · simp [min_eq_left h, sq_nonneg]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ha, sq_nonneg T]

/-- The cubic loss bound is pointwise and permits different endpoint values. -/
theorem clipped_product {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a*b - min a T * min b T ∧
    T*(a*b - min a T * min b T) ≤ a^3 + b^3 := by
  have hA := loss (T := T) ha
  have hB := loss (T := T) hb
  have hma : 0 ≤ min a T := le_min ha hT.le
  have hmb : 0 ≤ min b T := le_min hb hT.le
  refine ⟨sub_nonneg.mpr (mul_le_mul (min_le_left _ _) (min_le_left _ _) hmb ha), ?_⟩
  calc
    _ = b*(T*(a-min a T)) + min a T*(T*(b-min b T)) := by ring
    _ ≤ b*a^2 + min a T*b^2 := add_le_add (mul_le_mul_of_nonneg_left hA hb)
        (mul_le_mul_of_nonneg_left hB hma)
    _ ≤ b*a^2 + a*b^2 := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left a T) (sq_nonneg b)) (b*a^2)
    _ ≤ _ := by nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

/-- Simultaneously for any permutation e, raw correlation loses between zero
and twice the third moment divided by the cutoff. Division by cardinality gives
the identical assertion for normalized means. -/
theorem correlation_loss {X : Type*} [Fintype X] (f : X → ℝ) (e : X ≃ X)
    (hf : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 < T) :
    let d := (∑ x, f x * f (e x)) - ∑ x, min (f x) T * min (f (e x)) T
    0 ≤ d ∧ T*d ≤ 2 * ∑ x, (f x)^3 := by
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have h (x : X) := clipped_product hT (hf x) (hf (e x))
  refine ⟨Finset.sum_nonneg (fun x _ => (h x).1), ?_⟩
  calc
    _ ≤ ∑ x, ((f x)^3 + (f (e x))^3) := Finset.sum_le_sum (fun x _ => (h x).2)
    _ = _ := by rw [Finset.sum_add_distrib,e.sum_comp (fun x => (f x)^3)]; ring

#print axioms clipped_product
#print axioms correlation_loss

end CubicSiftClipAudit
