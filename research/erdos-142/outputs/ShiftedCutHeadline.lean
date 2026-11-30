import ShiftedCutIntegerBound
import ShiftedCutConstant

/-! An unconditional asymptotic bound for the largest progression-free subset
of the first N integers. Logarithms in the displayed exponent are base two. -/
namespace ShiftedCutHeadline
open Filter
noncomputable section

theorem shifted_cut_integer_bound :
    2.656741 < SevenCoefficient.coefficient ShiftedCutConstant.theta ∧
    SevenCoefficient.coefficient ShiftedCutConstant.theta < 2.656742 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient ShiftedCutConstant.theta+ε)*
        Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) :=
  ⟨ShiftedCutConstant.coefficient_bounds.1, ShiftedCutConstant.coefficient_bounds.2,
    ShiftedCutIntegerBound.improved_integer_lower_bound⟩

/-- The strictly rounded-up coefficient needs no extra asymptotic error. -/
theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.656742*Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient ShiftedCutConstant.theta
  have hc : c < 2.656742 := shifted_cut_integer_bound.2.1
  have h := shifted_cut_integer_bound.2.2 (2.656742-c) (sub_pos.mpr hc)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(2.656742-c))*
    Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) at h
  simpa only [show c+(2.656742-c)=2.656742 by ring] using h

end
#print axioms shifted_cut_integer_bound
#print axioms explicit_integer_lower_bound
end ShiftedCutHeadline
