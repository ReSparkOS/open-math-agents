import OptimizedCornerArea

/-! An explicit, slightly rounded-up coefficient for the optimized corner. -/
namespace OptimizedCornerHeadline
open Real Filter OptimizedCornerArea
open private log_two_bounds from ShiftedCutConstant
noncomputable section

/-- Limiting area of the preceding triangular deletion, including the Jacobian. -/
def precedingLimit : ℝ := 7/24-3/8192-(1/96)^2/4+
  (2*(11/24)*(25/96)*log (44/25)-2*(11/24)*(19/96)+(3/2)*(19/96)^2)/4

theorem improves_preceding_limit : precedingLimit < area := by
  have upper := log_div_le_sum_range_add (x:=(19/69:ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at upper
  unfold precedingLimit area
  linarith only [upper]

theorem coefficient_lt : SevenCoefficient.coefficient area < 2.656616 := by
  have ap : 0<area := by norm_num [area]
  have lp : 0<log 2 := log_pos (by norm_num)
  let x : ℝ := 0.08147133
  have lower := sum_range_le_log_div (x:=x) (by norm_num [x]) (by norm_num [x]) 6
  have compare : log ((1+x)/(1-x)) < log (4*area) :=
    log_lt_log (by norm_num [x]) (by norm_num [x,area])
  norm_num [x,Finset.sum_range_succ] at lower compare
  have logfour : (0.1633045:ℝ)<log (4*area) := by linarith only [lower,compare]
  have iden : log (1/area) = 2*log 2-log (4*area) := by
    rw [one_div,log_inv,log_mul (by norm_num) ap.ne', show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hi : logb 2 (1/area)<(2.656616/2:ℝ)^2 := by
    rw [logb,div_lt_iff₀ lp,iden]
    linarith only [logfour,log_two_bounds.2]
  have nonneg : 0≤logb 2 (1/area) :=
    (logb_pos (by norm_num) (by norm_num [area])).le
  have eqn := sq_sqrt nonneg
  have sp := sqrt_nonneg (logb 2 (1/area))
  unfold SevenCoefficient.coefficient
  nlinarith only [hi,eqn,sp]

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.656616*sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  let c := SevenCoefficient.coefficient area
  have h := integer_lower_bound (2.656616-c) (sub_pos.mpr coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(2.656616-c))*sqrt (logb 2 N))
    ≤ (rothNumberNat N : ℝ) at h
  simpa only [show c+(2.656616-c)=2.656616 by ring] using h

#print axioms improves_preceding_limit
#print axioms coefficient_lt
#print axioms explicit_integer_lower_bound
end
end OptimizedCornerHeadline
