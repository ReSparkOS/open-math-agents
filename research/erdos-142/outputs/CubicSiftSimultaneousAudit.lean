import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Simultaneously select one realization with small errors in a finite
family, using two exponential tests per observable. -/

namespace CubicSiftSimultaneousAudit
open scoped BigOperators

/-- Every signed error has the same subgaussian upper bound. If the sum of their
tail budgets is less than one, a positive-mass realization passes every test. -/
theorem select_good {I Ω : Type*} [Fintype I] [Fintype Ω]
    (μ : Ω → ℝ) (dev : I → Ω → ℝ) {lam t var : ℝ}
    (pos : 0 < lam) (mass : ∑ x, μ x = 1) (hμ : ∀ x, 0 ≤ μ x)
    (up : ∀ i, ∑ x, μ x * Real.exp (lam * dev i x) ≤ Real.exp var)
    (down : ∀ i, ∑ x, μ x * Real.exp (-lam * dev i x) ≤ Real.exp var)
    (budget : 2 * Fintype.card I * Real.exp var < Real.exp (lam*t)) :
    ∃ x, 0 < μ x ∧ ∀ i, |dev i x| < t := by
  classical
  let test (x : Ω) (i : I) := Real.exp (lam*dev i x) + Real.exp (-lam*dev i x)
  let score (x : Ω) := ∑ i, test x i
  have each (i : I) : ∑ x, μ x * test x i ≤ 2 * Real.exp var := by
    simp only [test,mul_add,Finset.sum_add_distrib]
    linarith [up i,down i]
  have mid : ∑ x, μ x * score x ≤ 2 * Fintype.card I * Real.exp var := by
    simp only [score,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : I, 2 * Real.exp var := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp; ring
  have exists_x : ∃ x, 0 < μ x ∧ score x < Real.exp (lam*t) := by
    by_contra! h
    have reverse : Real.exp (lam*t) ≤ ∑ x, μ x*score x := by
      calc
        _ = ∑ x, μ x*Real.exp (lam*t) := by rw [← Finset.sum_mul,mass,one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x _
          rcases (hμ x).eq_or_lt with he | hp
          · simp [← he]
          · exact mul_le_mul_of_nonneg_left (h x hp) hp.le
    linarith
  obtain ⟨x,hx,cut⟩ := exists_x
  refine ⟨x,hx,fun i => ?_⟩
  have both : test x i ≤ score x := Finset.single_le_sum (f := test x)
    (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i)
  dsimp [test] at both
  have a : Real.exp (lam*dev i x) < Real.exp (lam*t) := by
    linarith [Real.exp_pos (-lam*dev i x)]
  have b : Real.exp (-lam*dev i x) < Real.exp (lam*t) := by
    linarith [Real.exp_pos (lam*dev i x)]
  have a' := Real.exp_lt_exp.mp a
  have b' := Real.exp_lt_exp.mp b
  exact abs_lt.mpr ⟨by nlinarith, (mul_lt_mul_iff_right₀ pos).mp a'⟩

/-- Concrete budget for Q+2 tests each with single-site sensitivity 3/Q. -/
theorem uniform_budget {Q t : ℝ} (hQ : 0 < Q) (large : 2*(Q+2) < Real.exp (Q*t^2/18)) :
    2*(Q+2)*Real.exp (((t*Q/9)^2/2)*(9/Q)) < Real.exp ((t*Q/9)*t) := by
  let r := Q*t^2/18
  have a : ((t*Q/9)^2/2)*(9/Q) = r := by dsimp [r]; field_simp; ring
  have b : (t*Q/9)*t = r+r := by dsimp [r]; ring
  rw [a,b,Real.exp_add]
  exact mul_lt_mul_of_pos_right large (Real.exp_pos _)

#print axioms select_good
#print axioms uniform_budget

end CubicSiftSimultaneousAudit
