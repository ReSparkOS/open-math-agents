import SevenCoefficient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Certified rational enclosures for the shifted-cut area and base-two coefficient. -/
namespace ShiftedCutConstant
open Real
noncomputable section

def theta : ℝ := 4823/18432+(43/768)*log (43/24)

private theorem log_ratio :
    (0.583146285345615 : ℝ) < log (43/24) ∧ log (43/24) < 0.583146285345619 := by
  have lo := sum_range_le_log_div (x:=(19/67:ℝ)) (by norm_num) (by norm_num) 14
  have hi := log_div_le_sum_range_add (x:=(19/67:ℝ)) (by norm_num) (by norm_num) 14
  norm_num [Finset.sum_range_succ] at lo hi
  exact ⟨by linarith only [lo],by linarith only [hi]⟩

private theorem log_two_bounds :
    (0.69314718055994 : ℝ) < log 2 ∧ log 2 < 0.69314718055996 := by
  have lo := sum_range_le_log_div (x:=(1/3:ℝ)) (by norm_num) (by norm_num) 16
  have hi := log_div_le_sum_range_add (x:=(1/3:ℝ)) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at lo hi
  exact ⟨by linarith only [lo],by linarith only [hi]⟩

theorem theta_bounds : (0.2943146140666598:ℝ) < theta ∧ theta < 0.2943146140666602 := by
  unfold theta
  exact ⟨by linarith only [log_ratio.1],by linarith only [log_ratio.2]⟩

theorem theta_pos : 0 < theta := by linarith only [theta_bounds.1]
theorem theta_lt_one : theta < 1 := by linarith only [theta_bounds.2]
theorem eight_lt_theta : (6937277575883/23625000000000:ℝ) < theta := by
  linarith only [theta_bounds.1]

private theorem log_four_theta :
    (0.163188393183580 : ℝ) < log (4*theta) ∧ log (4*theta) < 0.163188393183601 := by
  let x : ℝ := 0.081413603312204
  let y : ℝ := 0.081413603312210
  have lo := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 7
  have hi := log_div_le_sum_range_add (x:=y) (by norm_num [y]) (by norm_num [y]) 7
  have near_lo : log ((1+x)/(1-x)) < log (4*theta) :=
    log_lt_log (by norm_num [x]) (by dsimp [x]; linarith only [theta_bounds.1])
  have near_hi : log (4*theta) < log ((1+y)/(1-y)) :=
    log_lt_log (mul_pos (by norm_num) theta_pos) (by dsimp [y]; linarith only [theta_bounds.2])
  norm_num [x,y,Finset.sum_range_succ] at lo hi near_lo near_hi
  exact ⟨by linarith only [lo,near_lo],by linarith only [hi,near_hi]⟩

theorem coefficient_tight_bounds :
    (2.6567415489078:ℝ) < SevenCoefficient.coefficient theta ∧
    SevenCoefficient.coefficient theta < 2.6567415489081 := by
  have lp : 0<log 2 := log_pos (by norm_num)
  have log_ident : log (1/theta) = 2*log 2 - log (4*theta) := by
    rw [one_div, log_inv, log_mul (by norm_num) theta_pos.ne',
      show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have lo : (2.6567415489078/2:ℝ)^2 < logb 2 (1/theta) := by
    rw [logb,lt_div_iff₀ lp,log_ident]
    linarith only [log_two_bounds.1,log_four_theta.2]
  have hi : logb 2 (1/theta) < (2.6567415489081/2:ℝ)^2 := by
    rw [logb,div_lt_iff₀ lp,log_ident]
    linarith only [log_two_bounds.2,log_four_theta.1]
  have root := sq_sqrt (show 0 ≤ logb 2 (1/theta) by linarith only [lo])
  have pos := sqrt_nonneg (logb 2 (1/theta))
  unfold SevenCoefficient.coefficient
  exact ⟨by nlinarith only [lo,root,pos],by nlinarith only [hi,root,pos]⟩

theorem coefficient_bounds :
    (2.656741:ℝ) < SevenCoefficient.coefficient theta ∧
    SevenCoefficient.coefficient theta < 2.656742 :=
  ⟨by linarith only [coefficient_tight_bounds.1], by linarith only [coefficient_tight_bounds.2]⟩

#print axioms coefficient_tight_bounds
#print axioms theta_bounds
#print axioms eight_lt_theta
#print axioms coefficient_bounds
end
end ShiftedCutConstant
