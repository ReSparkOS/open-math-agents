import SevenPolygonIntegerBound
import SevenCoefficient

/-! The seven-polygon integer theorem in the conventional base-two normalization. -/
namespace SevenPolygonBaseTwo
open Real Filter SevenCoefficient SevenPolygonIntegerBound
noncomputable section

private theorem convert_error {θ x : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hx : 1 ≤ x) (ε : ℝ) :
    (2:ℝ)^(-(coefficient θ+ε)*sqrt (logb 2 x)) =
      exp (-(2*sqrt (-log θ)+ε*sqrt (log 2))*sqrt (log x)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ -log θ := (neg_pos.mpr (log_neg hθ hθ')).le
  have hlog := log_nonneg hx
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  rw [coefficient,logb,logb,one_div,log_inv,sqrt_div ht,sqrt_div hlog]
  set v := sqrt (log 2)
  have hv : v ≠ 0 := (sqrt_pos.2 h₂).ne'
  have hs : v^2 = log 2 := sq_sqrt h₂.le
  rw [← hs]
  field_simp

/-- For each positive error the lower bound holds for all sufficiently large
integers N. The exponent, coefficient and logarithm use base two. -/
theorem eventual_lower_bound (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(coefficient theta+ε)*sqrt (logb 2 N)) ≤
      (rothNumberNat N : ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have old := leading_integer_bound (ε*sqrt (log 2)) (mul_pos he (sqrt_pos.2 h₂))
  filter_upwards [old,eventually_ge_atTop (1:ℕ)] with N hN hn
  rwa [convert_error (by norm_num [theta]) (by norm_num [theta]) (by exact_mod_cast hn)]

/-- One statement combines the strict comparison with the EHPS coefficient
and the lower bound for the integer Roth number using the same constant. -/
theorem improved_integer_lower_bound :
    coefficient theta < 2*sqrt (logb 2 (24/7)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*(2:ℝ)^(-(coefficient theta+ε)*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  refine ⟨?_,eventual_lower_bound⟩
  calc
    coefficient theta < coefficient (7/24) := seven_improves_EHPS
    _ = 2*sqrt (logb 2 (24/7)) := by
      unfold coefficient
      rw [show (1:ℝ)/(7/24)=24/7 by norm_num]

#print axioms eventual_lower_bound
#print axioms improved_integer_lower_bound

end
end SevenPolygonBaseTwo
