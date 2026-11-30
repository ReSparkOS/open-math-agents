import Mathlib.Tactic

/-! Three integer tags separate unit curvature from all other small residuals. -/
namespace IsolatedUnitCurvature

def tag (t i : ℤ) : ℤ := t * i + (if i = 2 then 1 else 0)

private theorem tag_bounds {t i : ℤ} (ht : 0 ≤ t) (hi : 0 ≤ i) (hi' : i ≤ 2) :
    0 ≤ tag t i ∧ tag t i ≤ 2*t + 1 := by
  interval_cases i <;> simp [tag] <;> omega

/-- With these gaps the only small nonzero residual comes from the two
outer roles around the middle role, and its value is exactly one. -/
theorem small_residual {B t H a b c k D : ℤ} (hH : 1 ≤ H) (ht : H + 3 < t)
    (hB : 4*t + H + 10 < B)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2)
    (formula : D = B*k + tag t a + tag t c - 2*tag t b) (small : |D| ≤ H) :
    k = 0 ∧ ((a = b ∧ b = c ∧ D = 0) ∨
      (b = 1 ∧ ((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) ∧ D = 1)) := by
  obtain ⟨down, up⟩ := abs_le.mp small
  have tpos : 0 ≤ t := by omega
  have Bpos : 0 ≤ B := by omega
  have ba := tag_bounds tpos ha ha'
  have bb := tag_bounds tpos hb hb'
  have bc := tag_bounds tpos hc hc'
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with neg | zero | pos
    · have bound := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) Bpos
      rw [mul_neg_one] at bound
      omega
    · exact zero
    · have bound := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) Bpos
      rw [mul_one] at bound
      omega
  refine ⟨hk, ?_⟩
  subst k
  clear ba bb bc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [tag] at formula ⊢ <;> omega

#print axioms small_residual

end IsolatedUnitCurvature
