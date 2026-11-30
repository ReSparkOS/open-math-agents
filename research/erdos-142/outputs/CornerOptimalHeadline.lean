import CornerOptimalArea
import CornerOptimalCoefficient

/-! An explicit, slightly rounded-up coefficient for the lower-corner witness. -/
namespace CornerOptimalHeadline
open Real Filter CornerOptimalArea
noncomputable section

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.647383343*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient area
  have h := integer_lower_bound (2.647383343-c) (sub_pos.mpr CornerOptimalCoefficient.coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(2.647383343-c))*sqrt (logb 2 N))
    ≤ (rothNumberNat N : ℝ) at h
  simpa only [show c+(2.647383343-c)=2.647383343 by ring] using h

#print axioms explicit_integer_lower_bound
end
end CornerOptimalHeadline
