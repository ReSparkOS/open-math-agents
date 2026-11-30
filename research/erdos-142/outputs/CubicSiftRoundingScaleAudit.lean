import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite-parameter budgets for the cubic-sifting Bernoulli rounding construction. -/

open Real

namespace CubicSiftRoundingScaleAudit

noncomputable def s (m : ℝ) := exp (-100*m)
noncomputable def T (m : ℝ) := exp (50*m)
noncomputable def ε (m : ℝ) := exp (-500*m)
noncomputable def muL (m : ℝ) := s m * (1-exp (-46*m)) - ε m

private theorem m_large {m : ℝ} (hm : (2:ℝ)^30 ≤ m) : 20000 ≤ m := by
  norm_num at hm; linarith

private theorem small_exp {x : ℝ} (hx : 10000 ≤ x) : exp (-x) ≤ 1/10000 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])

private theorem s_pow (m : ℝ) (k : ℕ) : (s m)^k = exp ((k:ℝ)*(-100*m)) := by
  rw [s,Real.exp_nat_mul]

private theorem small_error {m : ℝ} (hm : (2:ℝ)^30 ≤ m) (k : ℕ) (hk : k ≤ 3) :
    ε m ≤ (s m)^k/10000 := by
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have hm' := m_large hm
  have h0 : 0 ≤ m := by linarith
  have coarse : 10000 ≤ (500-100*(k:ℝ))*m := by
    nlinarith [mul_le_mul_of_nonneg_right hk' h0]
  calc
    _ = (s m)^k * exp (-((500-100*(k:ℝ))*m)) := by
      rw [ε,s_pow,← exp_add]; congr 1; ring
    _ ≤ (s m)^k*(1/10000) := mul_le_mul_of_nonneg_left (small_exp coarse)
      (pow_nonneg (exp_pos _).le _)
    _ = _ := by ring

private theorem cubic_room {m : ℝ} (hm : (2:ℝ)^30 ≤ m) : 2000*m+10000 ≤ m^3 := by
  have hm' := m_large hm
  calc
    _ ≤ 100*100*m := by linarith
    _ ≤ m*m*m := by gcongr <;> linarith
    _ = _ := by ring

private theorem ambient_scale {m Q : ℝ} (hm : (2:ℝ)^30 ≤ m) (hQ : exp (m^3) ≤ Q)
    {a : ℝ} (ha : a ≤ 2000) : 10000 ≤ Q*exp (-a*m) := by
  have hm' := m_large hm
  have room := cubic_room hm
  have : 10000 ≤ m^3-a*m := by
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ m by linarith)]
  calc
    10000 ≤ exp (m^3-a*m) := by linarith [Real.add_one_le_exp (m^3-a*m)]
    _ = exp (m^3)*exp (-a*m) := by rw [←exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ (exp_pos _).le

theorem muL_floor {m : ℝ} (hm : (2:ℝ)^30 ≤ m) : (999/1000:ℝ)*s m ≤ muL m := by
  have hm' := m_large hm
  have clip : exp (-46*m) ≤ 1/10000 := by
    rw [show -46*m = -(46*m) by ring]; exact small_exp (by linarith)
  have er := small_error hm 1 (by decide)
  simp only [pow_one] at er
  unfold muL; nlinarith [mul_le_mul_of_nonneg_left clip (exp_pos (-100*m)).le,
    show 0 < s m from exp_pos _]

theorem muL_pos {m : ℝ} (hm : (2:ℝ)^30 ≤ m) : 0 < muL m :=
  (mul_pos (by norm_num) (exp_pos (-100*m))).trans_le (muL_floor hm)

theorem log_budget {m α : ℝ} (hm : (2:ℝ)^30 ≤ m) (lo : muL m ≤ α) :
    1+log (1/α) ≤ 102*m := by
  have h0 := (muL_pos hm).trans_le lo
  have hm' := m_large hm
  have hsmall : exp (-m) ≤ 1/10000 := small_exp (by linarith)
  have cut : exp (-(101*m)) ≤ α := calc
    _ = s m*exp (-m) := by rw [s,←exp_add]; congr 1; ring
    _ ≤ (999/1000)*s m := by
      rw [mul_comm (999/1000)]
      exact mul_le_mul_of_nonneg_left (hsmall.trans (by norm_num)) (exp_pos _).le
    _ ≤ _ := (muL_floor hm).trans lo
  have lower := Real.log_le_log (exp_pos _) cut
  rw [log_exp] at lower
  rw [one_div,Real.log_inv]; linarith

theorem ap_budget {m Q : ℝ} (hm : (2:ℝ)^30 ≤ m) (hQ : exp (m^3) ≤ Q) :
    ((s m)^3*exp (-2)+s m/Q+ε m)/(muL m)^3 < 1/4 := by
  have hs : 0 < s m := exp_pos _
  have hQ' : 0 < Q := (exp_pos _).trans_le hQ
  have b := ambient_scale hm hQ (a := 200) (by norm_num)
  have id : (s m)^2 = exp (-200*m) := by rw [s_pow]; apply congrArg exp; push_cast; ring
  rw [←id] at b
  have diag : s m/Q ≤ (s m)^3/10000 := by
    rw [div_le_iff₀ hQ']; nlinarith [mul_le_mul_of_nonneg_left b hs.le]
  have exp2 : exp (-2) ≤ 1/5 := by
    rw [exp_neg,← one_div]; apply one_div_le_one_div_of_le (by norm_num)
    have h := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num); linarith
  have hm3 := pow_le_pow_left₀ (mul_nonneg (by norm_num) hs.le) (muL_floor hm) 3
  rw [div_lt_iff₀ (pow_pos (muL_pos hm) _)]
  nlinarith [small_error hm 3 (by decide),mul_le_mul_of_nonneg_left exp2 (pow_nonneg hs.le 3),pow_pos hs 3]

theorem tails_budget {m Q : ℝ} (hm : (2:ℝ)^30 ≤ m) (hQ : exp (m^3) ≤ Q) :
    2*(Q+2) < exp (Q*(ε m)^2/18) := by
  have hQ' : 0 < Q := (exp_pos _).trans_le hQ
  have hm' := m_large hm
  have Qone : 1 ≤ Q := (Real.one_le_exp (by positivity : 0 ≤ m^3)).trans hQ
  have h := ambient_scale hm hQ (a := 2000) (by norm_num)
  have id : (ε m)^4 = exp (-2000*m) := by
    rw [ε,←Real.exp_nat_mul]; apply congrArg exp; push_cast; ring
  rw [←id] at h
  have h0 : 0 ≤ Q*(ε m)^2/18 := by positivity
  have quadratic := Real.quadratic_le_exp_of_nonneg h0
  nlinarith [mul_le_mul_of_nonneg_left h hQ'.le]

theorem score_gate {m : ℝ} (hm : (2:ℝ)^30 ≤ m) :
    (s m)^2*exp (1/512)+ε m < (1-(1:ℝ)/2^10)*(1+(1:ℝ)/2^7)*(muL m)^2 := by
  have hs : 0 < s m := exp_pos _
  have bound := Real.exp_bound_div_one_sub_of_interval (x := (1/512:ℝ)) (by norm_num) (by norm_num)
  norm_num at bound
  have lower := pow_le_pow_left₀ (mul_nonneg (by norm_num) hs.le) (muL_floor hm) 2
  norm_num
  nlinarith [small_error hm 2 (by decide), mul_le_mul_of_nonneg_left bound (sq_nonneg (s m)), sq_pos_of_pos hs]

end CubicSiftRoundingScaleAudit

#print axioms CubicSiftRoundingScaleAudit.muL_floor
#print axioms CubicSiftRoundingScaleAudit.muL_pos
#print axioms CubicSiftRoundingScaleAudit.log_budget
#print axioms CubicSiftRoundingScaleAudit.ap_budget
#print axioms CubicSiftRoundingScaleAudit.tails_budget
#print axioms CubicSiftRoundingScaleAudit.score_gate
