import VariableCutGeometry

/-! A single slanted cut suffices for the lower corner of the variable cut. -/

namespace VariableCutGeometry

theorem lowGuard_of_linear {w : Pt} (hn : 0 ≤ n w) (ha : a w < 1/2)
    (guard : 33/560 < n w ∨ a w < 5693/10000 - 5 * n w / 4) : lowGuard w := by
  have hz : 0 < 107/560 + 2*n w := by linarith
  rcases guard with above | below
  · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
    have rearrange := mul_pos (sub_pos.mpr ha) hz
    nlinarith only [rearrange, sq_nonneg (n w - 57/560)]
  · apply Or.inr
    apply Or.inl
    have rearrange := mul_pos (sub_pos.mpr below) hz
    nlinarith only [rearrange, sq_nonneg (n w - 80433/1400000)]

#print axioms lowGuard_of_linear
end VariableCutGeometry
