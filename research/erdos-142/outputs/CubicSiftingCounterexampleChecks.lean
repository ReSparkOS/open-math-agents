import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite and scalar steps used in the obstruction to a cubic endpoint cost.
The lower bounds on the endpoint entropies are hypotheses of the cost theorem. -/

namespace CubicSiftingCounterexampleChecks

theorem global_threshold : (1 : ℝ) < (1 - 1/2^10) * (1 + 1/2^7) := by norm_num

theorem restricted_threshold :
    (1 : ℝ) < (1 - 1/2^11) * (1 - 1/2^10) * (1 + 1/2^7) := by norm_num

theorem cost_exceeds {c K D m u k₁ k₂ : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D) (hm : 0 < m)
    (hu : u ≤ K*m) (h₁ : c*m^2 ≤ k₁) (h₂ : c*m^2 ≤ k₂)
    (hlarge : D*K^3/c^2 < m) : D*u^3 < k₁*k₂ := by
  have cut : D*K^3 < m*c^2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hlarge
  have cube : u^3 ≤ (K*m)^3 := by
    rcases le_or_gt 0 u with h | h
    · exact pow_le_pow_left₀ h hu 3
    · have hneg : u^3 < 0 := by
        rw [pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h
      exact hneg.le.trans (by positivity)
  have hlower := mul_le_mul h₁ h₂ (by positivity) (by linarith [show 0 ≤ c*m^2 by positivity])
  calc
    D*u^3 ≤ D*(K*m)^3 := mul_le_mul_of_nonneg_left cube hD
    _ = (D*K^3)*m^3 := by ring
    _ < (m*c^2)*m^3 := mul_lt_mul_of_pos_right cut (by positivity)
    _ = (c*m^2)*(c*m^2) := by ring
    _ ≤ k₁*k₂ := hlower

theorem eventually_exceeds (c K D : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ u k₁ k₂ : ℝ,
      u ≤ K*m → c*(m:ℝ)^2 ≤ k₁ → c*(m:ℝ)^2 ≤ k₂ → D*u^3 < k₁*k₂ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (D*K^3/c^2))
  refine ⟨M, ?_⟩
  intro m hm u k₁ k₂ hu h₁ h₂
  have h : max 0 (D*K^3/c^2) < (m:ℝ) := hM.trans_le (by exact_mod_cast hm)
  exact cost_exceeds hc hK hD ((le_max_left _ _).trans_lt h) hu h₁ h₂
    ((le_max_right _ _).trans_lt h)

noncomputable def corr {G : Type*} [Fintype G] [Add G] (f : G → ℝ) (t : G) : ℝ :=
  (∑ x, f x * f (x+t))/(Fintype.card G : ℝ)

theorem corr_product {G H : Type*} [Fintype G] [Fintype H] [Add G] [Add H]
    (f : G → ℝ) (g : H → ℝ) (t : G) (s : H) :
    corr (fun x : G × H => f x.1 * g x.2) (t,s) = corr f t * corr g s := by
  classical
  unfold corr
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Prod.fst_add, Prod.snd_add]
  simp_rw [show ∀ x : G, ∀ y : H, f x * g y * (f (x+t) * g (y+s)) =
    (f x * f (x+t)) * (g y * g (y+s)) by intros; ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem normalized_indicator_corr_le {G : Type*} [Fintype G] [Nonempty G] [Add G]
    (f : G → ℝ) (b : ℝ) (hn : ∑ x, f x = (Fintype.card G : ℝ))
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1/b) (t : G) : corr f t ≤ 1/b := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  calc
    ∑ x, f x * f (x+t) ≤ ∑ x, f x * (1/b) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf' _) (hf _))
    _ = _ := by rw [← Finset.sum_mul, hn, mul_comm]

end CubicSiftingCounterexampleChecks

#print axioms CubicSiftingCounterexampleChecks.global_threshold
#print axioms CubicSiftingCounterexampleChecks.restricted_threshold
#print axioms CubicSiftingCounterexampleChecks.cost_exceeds
#print axioms CubicSiftingCounterexampleChecks.eventually_exceeds
#print axioms CubicSiftingCounterexampleChecks.corr_product
#print axioms CubicSiftingCounterexampleChecks.normalized_indicator_corr_le
