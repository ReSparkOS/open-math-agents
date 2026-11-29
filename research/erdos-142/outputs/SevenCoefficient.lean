import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Exact conversion of the asymptotic exponential to its base-two coefficient. -/
namespace SevenCoefficient
open Real
noncomputable section

def coefficient (θ : ℝ) : ℝ := 2 * sqrt (logb 2 (1/θ))

theorem exp_eq_base_two {θ N : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hN : 1 ≤ N) :
    exp (-2 * sqrt ((-log θ) * log N)) =
      (2 : ℝ)^(-(coefficient θ) * sqrt (logb 2 N)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ -log θ := (neg_pos.mpr (log_neg hθ hθ')).le
  have hn : 0 ≤ log N := log_nonneg hN
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  rw [coefficient,logb,logb,one_div,log_inv,sqrt_mul ht,sqrt_div ht,sqrt_div hn]
  set v := sqrt (log 2)
  have hv : v ≠ 0 := (sqrt_pos.2 h₂).ne'
  have sq : v^2 = log 2 := sq_sqrt h₂.le
  rw [← sq]
  field_simp

/-- Increasing the tile area strictly improves the coefficient on (0,1). -/
theorem coefficient_lt_of_area_gt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    coefficient b < coefficient a := by
  have hb' := ha.trans hab
  have one : (1:ℝ) < 1/b := (lt_div_iff₀ hb').2 (by linarith)
  have recip : (1:ℝ)/b < 1/a := one_div_lt_one_div_of_lt ha hab
  unfold coefficient
  exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (logb_pos (by norm_num) one).le
    (logb_lt_logb (by norm_num) (by positivity) recip)) (by norm_num)

theorem seven_improves_EHPS :
    coefficient (17164320660371/58500000000000) < coefficient (7/24) :=
  coefficient_lt_of_area_gt (by norm_num) (by norm_num) (by norm_num)

#print axioms exp_eq_base_two
#print axioms coefficient_lt_of_area_gt
#print axioms seven_improves_EHPS

end
end SevenCoefficient
