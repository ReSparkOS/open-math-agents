import CubicSiftProductMomentAudit
import CubicSiftProgressionAudit

/-! The real weighted input for the cubic sifting example, before truncation
or random rounding. All normalized sums are for the actual finite product. -/

namespace CubicSiftWeightedInputAudit
noncomputable section
open scoped BigOperators ComplexConjugate
open CubicSiftProductMomentAudit

variable {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)]

def weight (s : ℝ) (x : Group p) := kernel p (-s) x
def mean (f : Group p → ℝ) := ∑ x, CubicSiftMomentAudit.mass (Group p) * f x
def corr (f : Group p → ℝ) (t : Group p) := mean p (fun x => f x * f (x+t))
def progression (f : Group p → ℝ) :=
  (∑ x, ∑ t, f (x-t)*f x*f (x+t)) / (Fintype.card (Group p):ℝ)^2

theorem factor_eq_real {q : ℕ} [NeZero q] (s : ℝ) (x : ZMod q) :
    CubicSiftProgressionAudit.factor q s x =
      (CubicSiftRealKernelAudit.kernel (-s) x : ℂ) := by
  change (∑ i : Fin 5, (if i=0 then 1 else -(s:ℂ)) *
    ZMod.stdAddChar (((![0,1,-1,2,-2] i : ℤ):ZMod q)*x)) = _
  simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, if_true, if_false, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num
  have neg (a : ZMod q) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
    rw [← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  simp only [CubicSiftRealKernelAudit.kernel, CubicSiftRealKernelAudit.phi]
  push_cast
  simp only [neg_mul, neg]
  have h₁ := Complex.add_conj (ZMod.stdAddChar x)
  have h₂ := Complex.add_conj (ZMod.stdAddChar (2*x))
  push_cast at h₁ h₂
  linear_combination (- (s:ℂ))*h₁ + (-(s:ℂ))*h₂

theorem weight_mean (hp : ∀ i, 11 ≤ p i) (s : ℝ) : mean p (weight p s) = 1 := by
  calc
    _ = ∑ x : Group p, ∏ i, ((p i : ℝ)⁻¹*CubicSiftRealKernelAudit.kernel (-s) (x i)) := by
      simp only [mean, weight, kernel, mass_product, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x : ZMod (p i), (p i : ℝ)⁻¹*CubicSiftRealKernelAudit.kernel (-s) x :=
      (Fintype.prod_sum (fun i (x : ZMod (p i)) =>
        (p i : ℝ)⁻¹*CubicSiftRealKernelAudit.kernel (-s) x)).symm
    _ = 1 := by
      change (∏ i, CubicSiftRealKernelAudit.mean (CubicSiftRealKernelAudit.kernel (p:=p i) (-s))) = 1
      simp only [CubicSiftRealKernelAudit.kernel_mean (hp _), Finset.prod_const_one]

theorem weight_correlation (hp : ∀ i, 11 ≤ p i) (s : ℝ) (t : Group p) :
    corr p (weight p s) t = kernel p (s^2) t := by
  have h := CubicSiftSemigroupAudit.product_kernel_semigroup p hp (-s) (-s) 0 (-t)
  simp only [Pi.zero_apply,Pi.neg_apply,zero_sub,neg_neg,CubicSiftSemigroupAudit.kernel_even,
    ← sq, neg_sq] at h
  calc
    _ = ∑ z : Group p, ∏ i,
        ((p i : ℝ)⁻¹*(CubicSiftRealKernelAudit.kernel (-s) (z i) *
          CubicSiftRealKernelAudit.kernel (-s) (-(t i)-z i))) := by
      unfold corr mean weight kernel
      apply Finset.sum_congr rfl; intro z _
      simp only [mass_product, Finset.prod_mul_distrib, Pi.add_apply,
        show ∀ i, -(t i)-z i = -(z i + t i) by intro; abel,
        CubicSiftSemigroupAudit.kernel_even]
    _ = _ := h

theorem weight_second_moment (hp : ∀ i, 11 ≤ p i) (s : ℝ) :
    mean p (fun x => (weight p s x)^2) = (1+4*s^2)^D := by
  have h := weight_correlation p hp s 0
  norm_num [corr,kernel,CubicSiftRealKernelAudit.kernel,CubicSiftRealKernelAudit.phi,
    sq,mul_comm,mul_assoc] at h ⊢
  exact h

theorem weight_progressions (hp : ∀ i, 11 ≤ p i) (s : ℝ) :
    progression p (weight p s) = (1-2*s^3)^D := by
  have h := CubicSiftProgressionAudit.product_progression_average p hp (s : ℂ)
  have link (x : Group p) : CubicSiftProgressionAudit.productFactor p s x = (weight p s x : ℂ) := by
    simp [CubicSiftProgressionAudit.productFactor, weight, kernel, factor_eq_real]
  simp_rw [link] at h
  apply Complex.ofReal_injective
  unfold progression
  push_cast
  simpa [CubicSiftProductMomentAudit.Group,Fintype.card_pi] using h

private theorem phi_le_four {q : ℕ} [NeZero q] (x : ZMod q) :
    CubicSiftRealKernelAudit.phi x ≤ 4 := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  rw [CubicSiftRealKernelAudit.phi_int]
  linarith [Real.cos_le_one (2*Real.pi*j/q),Real.cos_le_one (4*Real.pi*j/q)]

theorem weight_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/4) (x : Group p) :
    0 ≤ weight p s x := by
  unfold weight kernel
  apply Finset.prod_nonneg; intro i _
  unfold CubicSiftRealKernelAudit.kernel
  linarith [mul_le_mul_of_nonneg_left (phi_le_four (x i)) hs]

theorem correlation_le_score (hp : ∀ i, 11 ≤ p i) {s : ℝ} (hs : s^2 ≤ 1/4) (t : Group p) :
    corr p (weight p s) t ≤ Real.exp (s^2 * score p t) := by
  rw [weight_correlation p hp]
  unfold kernel score
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _; exact CubicSiftRealKernelAudit.kernel_nonnegative (sq_nonneg s) hs _
  · intro i _
    unfold CubicSiftRealKernelAudit.kernel
    linarith [Real.add_one_le_exp (s^2*CubicSiftRealKernelAudit.phi (t i))]

theorem cubic_input (m : ℕ) (hm : 4 ≤ m) (q : Fin (m^3) → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, 11 ≤ q i) :
    let F := weight q (1/(m:ℝ))
    (∀ x, 0 ≤ F x) ∧ mean q F = 1 ∧
    (∀ t, corr q F t = kernel q (1/(m:ℝ)^2) t) ∧
    mean q (fun x => (F x)^2) ≤ Real.exp (4*m) ∧
    progression q F ≤ Real.exp (-2) ∧ Real.exp (-2) < 1/4 := by
  dsimp only
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0:ℝ) < m := by linarith
  have hsmall : 1/(m:ℝ) ≤ 1/4 := by apply one_div_le_one_div_of_le (by norm_num) hm4
  refine ⟨weight_nonneg q (by positivity) hsmall, weight_mean q hq _, ?_, ?_, ?_, ?_⟩
  · intro t; simpa only [div_pow, one_pow] using weight_correlation q hq (1/(m:ℝ)) t
  · rw [weight_second_moment q hq]
    calc
      _ ≤ (Real.exp (4*(1/(m:ℝ))^2))^(m^3) := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (4*(1/(m:ℝ))^2)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  · rw [weight_progressions q hq]
    have hnon : 0 ≤ 1-2*(1/(m:ℝ))^3 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(m:ℝ)) hsmall 3
      have h' : (1/4:ℝ)^3 = 1/64 := by norm_num
      linarith
    calc
      _ ≤ (Real.exp (-(2*(1/(m:ℝ))^3)))^(m^3) := pow_le_pow_left₀ hnon
        (by linarith [Real.add_one_le_exp (-(2*(1/(m:ℝ))^3))]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  · rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    have one : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith

end
end CubicSiftWeightedInputAudit

#print axioms CubicSiftWeightedInputAudit.factor_eq_real
#print axioms CubicSiftWeightedInputAudit.weight_mean
#print axioms CubicSiftWeightedInputAudit.weight_correlation
#print axioms CubicSiftWeightedInputAudit.weight_second_moment
#print axioms CubicSiftWeightedInputAudit.weight_progressions
#print axioms CubicSiftWeightedInputAudit.correlation_le_score
#print axioms CubicSiftWeightedInputAudit.cubic_input
