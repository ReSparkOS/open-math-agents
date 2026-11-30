import ThreeSupportArea

/-! An explicit, slightly rounded-up coefficient for the three-support witness. -/
namespace ThreeSupportHeadline
open Real Filter ThreeSupportArea
open private log_two_bounds from ShiftedCutConstant
noncomputable section

theorem area_gt : (0.2962719:ℝ) < area := by norm_num [area,ThreeSupportWindow.area]

theorem coefficient_lt : SevenCoefficient.coefficient area < 2.6495327 := by
  have ap : 0<area := by norm_num [area,ThreeSupportWindow.area]
  have lp : 0<log 2 := log_pos (by norm_num)
  let x : ℝ := 0.08470503987
  have lower := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 6
  have compare : log ((1+x)/(1-x)) < log (4*area) :=
    log_lt_log (by norm_num [x]) (by norm_num [x,area,ThreeSupportWindow.area])
  norm_num [x,Finset.sum_range_succ] at lower compare
  have logfour : (0.1698170021:ℝ)<log (4*area) := by linarith only [lower,compare]
  have iden : log (1/area) = 2*log 2-log (4*area) := by
    rw [one_div,log_inv,log_mul (by norm_num) ap.ne', show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hi : logb 2 (1/area)<(2.6495327/2:ℝ)^2 := by
    rw [logb,div_lt_iff₀ lp,iden]
    linarith only [logfour,log_two_bounds.2]
  have nonneg : 0≤logb 2 (1/area) :=
    (logb_pos (by norm_num) (by norm_num [area,ThreeSupportWindow.area])).le
  have eqn := sq_sqrt nonneg
  have sp := sqrt_nonneg (logb 2 (1/area))
  unfold SevenCoefficient.coefficient
  nlinarith only [hi,eqn,sp]

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6495327*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient area
  have h := integer_lower_bound (2.6495327-c) (sub_pos.mpr coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(2.6495327-c))*sqrt (logb 2 N))
    ≤ (rothNumberNat N : ℝ) at h
  simpa only [show c+(2.6495327-c)=2.6495327 by ring] using h

#print axioms area_gt
#print axioms coefficient_lt
#print axioms explicit_integer_lower_bound
end
end ThreeSupportHeadline
