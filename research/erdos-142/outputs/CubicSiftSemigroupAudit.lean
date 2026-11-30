import CubicSiftRealKernelAudit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact normalized convolution of the physical four real modes. -/

namespace CubicSiftSemigroupAudit
open CubicSiftRealKernelAudit
open private phase_zero from CubicSiftRealKernelAudit
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ} [NeZero p]

theorem kernel_even (w : ℝ) (x : ZMod p) : kernel w (-x) = kernel w x := by
  have neg (z : ZMod p) : ZMod.stdAddChar (-z) = conj (ZMod.stdAddChar z) := by
    rw [← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  unfold kernel phi
  rw [show (2:ZMod p)*(-x) = -(2*x) by ring,neg,neg]
  simp

private def c (w : ℝ) (i : Fin 5) : ℂ := if i=0 then 1 else w

private theorem expansion (w : ℝ) (z : ZMod p) :
    (kernel w z : ℂ) = ∑ i : Fin 5, c w i * phase i z := by
  rw [Fin.sum_univ_succ (f := fun i : Fin 5 => c w i*phase i z)]
  simp only [c, Fin.succ_ne_zero, if_false, phase_zero, AddChar.zero_apply,
    ← Finset.mul_sum, phase_sum]
  simp [kernel]

private theorem phase_gram (hp : 11 ≤ p) (x y : ZMod p) (i j : Fin 5) :
    (p:ℂ)⁻¹*(∑ z, phase i (x-z)*phase j (z-y)) =
    if i=j then phase i (x-y) else 0 := by
  classical
  have factors (z : ZMod p) : phase i (x-z)*phase j (z-y) =
      (phase i x * phase j (-y)) * ((phase (p:=p) j - phase i : AddChar (ZMod p) ℂ) z) := by
    rw [AddChar.sub_apply]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [factors]
  rw [← Finset.mul_sum, AddChar.sum_eq_ite, ZMod.card]
  by_cases h : i=j
  · subst j
    simp only [sub_self,if_true,sub_eq_add_neg,AddChar.map_add_eq_mul]
    have hpn : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    field_simp
  · have hne : (phase (p:=p) j - phase i) ≠ 0 := sub_ne_zero.mpr ((phase_injective hp).ne (Ne.symm h))
    simp [hne,h]

theorem kernel_convolution (hp : 11 ≤ p) (w v : ℝ) (x y : ZMod p) :
    mean (fun z => kernel w (x-z) * kernel v (z-y)) = kernel (w*v) (x-y) := by
  classical
  apply Complex.ofReal_injective
  unfold mean
  push_cast
  simp_rw [expansion]
  have swap (T : ZMod p → Fin 5 → Fin 5 → ℂ) :
      (∑ z, ∑ i, ∑ j, T z i j) = ∑ i, ∑ j, ∑ z, T z i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [swap]
  have single (i j : Fin 5) :
      (∑ z : ZMod p, (p:ℂ)⁻¹ * (c w i * phase i (x-z) * (c v j * phase j (z-y)))) =
      if i=j then c (w*v) i * phase i (x-y) else 0 := by
    have fact (z : ZMod p) :
        (p:ℂ)⁻¹ * (c w i * phase i (x-z) * (c v j * phase j (z-y))) =
        (c w i * c v j) * ((p:ℂ)⁻¹ * (phase i (x-z) * phase j (z-y))) := by ring
    simp_rw [fact]
    rw [← Finset.mul_sum, ← Finset.mul_sum, phase_gram hp]
    by_cases hij : i=j
    · subst j; by_cases h0 : i=0 <;> simp [c,h0]
    · simp [hij]
  simp_rw [single]
  simp

theorem kernel_semigroup (hp : 11 ≤ p) (w v : ℝ) (x y : ZMod p) :
    mean (fun z => kernel w (x-z)*kernel v (y-z)) = kernel (w*v) (x-y) := by
  have even (z : ZMod p) : kernel v (y-z) = kernel v (z-y) := by
    rw [show y-z = -(z-y) by abel, kernel_even]
  simpa only [even] using kernel_convolution hp w v x y

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem product_kernel_semigroup (p : I → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 11 ≤ p i) (w v : ℝ) (x y : ∀ i, ZMod (p i)) :
    (∑ z : ∀ i, ZMod (p i), ∏ i,
      ((p i:ℝ)⁻¹*(kernel w (x i-z i)*kernel v (y i-z i)))) =
    ∏ i, kernel (w*v) (x i-y i) := by
  rw [← Fintype.prod_sum (fun i (z : ZMod (p i)) =>
    (p i:ℝ)⁻¹*(kernel w (x i-z)*kernel v (y i-z)))]
  exact Finset.prod_congr rfl fun i _ => kernel_semigroup (hp i) w v (x i) (y i)

end
end CubicSiftSemigroupAudit

#print axioms CubicSiftSemigroupAudit.kernel_even
#print axioms CubicSiftSemigroupAudit.kernel_convolution
#print axioms CubicSiftSemigroupAudit.kernel_semigroup
#print axioms CubicSiftSemigroupAudit.product_kernel_semigroup
