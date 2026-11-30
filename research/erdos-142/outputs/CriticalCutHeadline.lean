import CriticalCutIntegerBound
import CriticalCutConstant

/-! An unconditional asymptotic bound for the largest progression-free subset
of the first N integers. Logarithms in the displayed exponent are base two. -/
namespace CriticalCutHeadline
open Filter
noncomputable section

theorem critical_cut_integer_bound :
    2.658026 < SevenCoefficient.coefficient CriticalCutConstant.theta ∧
    SevenCoefficient.coefficient CriticalCutConstant.theta < 2.658027 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient CriticalCutConstant.theta+ε)*
        Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) :=
  ⟨CriticalCutConstant.coefficient_bounds.1, CriticalCutConstant.coefficient_bounds.2,
    CriticalCutIntegerBound.improved_integer_lower_bound⟩

/-- The strictly rounded-up coefficient needs no extra asymptotic error. -/
theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.658027*Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient CriticalCutConstant.theta
  have hc : c < 2.658027 := critical_cut_integer_bound.2.1
  have h := critical_cut_integer_bound.2.2 (2.658027-c) (sub_pos.mpr hc)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(2.658027-c))*
    Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) at h
  simpa only [show c+(2.658027-c)=2.658027 by ring] using h

end
#print axioms critical_cut_integer_bound
#print axioms explicit_integer_lower_bound
end CriticalCutHeadline
