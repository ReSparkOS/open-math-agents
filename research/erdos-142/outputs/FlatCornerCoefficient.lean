import FlatCornerWindow
import ShiftedCutConstant

/-! A certified base-two coefficient interval for the rational lower-corner
witness. The endpoint computations use rational logarithm-series bounds. -/
namespace FlatCornerCoefficient
open Real FlatCornerWindow
open private log_two_bounds from ShiftedCutConstant
noncomputable section

theorem area_bounds : (0.29713014475455:ℝ)<area ∧ area<0.29713014475456 := by
  norm_num [area]

private theorem log_four_area :
    (0.1727093227866:ℝ)<log (4*area) ∧ log (4*area)<0.1727093227867 := by
  let x : ℝ := 0.086140647168507
  let y : ℝ := 0.086140647168508
  have lower := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 7
  have upper := log_div_le_sum_range_add (x:=y) (by norm_num [y]) (by norm_num [y]) 7
  have lx : log ((1+x)/(1-x)) < log (4*area) :=
    log_lt_log (by norm_num [x]) (by norm_num [x,area])
  have ly : log (4*area)<log ((1+y)/(1-y)) :=
    log_lt_log (by norm_num [area]) (by norm_num [y,area])
  norm_num [x,y,Finset.sum_range_succ] at lower upper lx ly
  exact ⟨by linarith only [lower,lx],by linarith only [upper,ly]⟩

theorem coefficient_bounds :
    (2.646381013:ℝ)<SevenCoefficient.coefficient area ∧
    SevenCoefficient.coefficient area<2.646381014 := by
  have lp : 0<log 2 := log_pos (by norm_num)
  have ap : 0<area := by linarith only [area_bounds.1]
  have iden : log (1/area) = 2*log 2-log (4*area) := by
    rw [one_div,log_inv,log_mul (by norm_num) ap.ne',show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have lo : (2.646381013/2:ℝ)^2 < logb 2 (1/area) := by
    rw [logb,lt_div_iff₀ lp,iden]
    linarith only [log_two_bounds.1,log_four_area.2]
  have hi : logb 2 (1/area)<(2.646381014/2:ℝ)^2 := by
    rw [logb,div_lt_iff₀ lp,iden]
    linarith only [log_two_bounds.2,log_four_area.1]
  have sq := sq_sqrt (show 0≤logb 2 (1/area) by linarith only [lo])
  have pos := sqrt_nonneg (logb 2 (1/area))
  unfold SevenCoefficient.coefficient
  exact ⟨by nlinarith only [lo,sq,pos],by nlinarith only [hi,sq,pos]⟩

theorem coefficient_lt : SevenCoefficient.coefficient area<2.646381014 := by
  linarith only [coefficient_bounds.2]

#print axioms area_bounds
#print axioms coefficient_bounds
#print axioms coefficient_lt
end
end FlatCornerCoefficient
