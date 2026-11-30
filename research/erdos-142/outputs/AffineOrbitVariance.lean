import Mathlib.Tactic

/-! A complete affine orbit has the exact finite-population variance on
every common fine target, whatever its shape. -/
namespace AffineOrbitVariance
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def evaluatePair (i j : F) (h : i≠j) : F×F ≃ F×F where
  toFun u := (u.1*i+u.2,u.1*j+u.2)
  invFun v := ((v.1-v.2)/(i-j), v.1-((v.1-v.2)/(i-j))*i)
  left_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring

private theorem cross (f : F → ℝ) (hf : ∑ u, f u=0) (i j : F) :
    ∑ a : F, ∑ b : F, f (a*i+b)*f (a*j+b) =
      if i=j then (Fintype.card F:ℝ)*(∑ b : F, (f b)^2) else 0 := by
  by_cases h : i=j
  · subst j
    simp only [←sq]
    have one (a : F) : ∑ b : F, (f (a*i+b))^2 = ∑ b : F, (f b)^2 :=
      Equiv.sum_comp (Equiv.addLeft (a*i)) (fun b => (f b)^2)
    simp [one]
  · rw [if_neg h]
    let g (u : F×F) := f u.1*f u.2
    have re := (evaluatePair i j h).sum_comp g
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at re
    change (∑ a : F, ∑ b : F, f (a*i+b)*f (a*j+b)) =
      (∑ a : F, ∑ b : F, f a*f b) at re
    simpa only [← Finset.mul_sum,hf,mul_zero,Finset.sum_const_zero] using re

def discrepancy (f : F → ℝ) (Q : Finset F) (a b : F) := ∑ i ∈ Q, f (a*i+b)

/-- For a centered profile, removing the zero slope gives the finite
population correction exactly. No progression assumptions on the target Q. -/
theorem variance (f : F → ℝ) (hf : ∑ u, f u=0) (Q : Finset F) :
    ∑ a ∈ (univ.erase (0:F)), ∑ b : F, (discrepancy f Q a b)^2 =
      (Q.card:ℝ)*((Fintype.card F:ℝ)-Q.card)*(∑ x : F, (f x)^2) := by
  have expand (a b : F) : (discrepancy f Q a b)^2 =
      ∑ i ∈ Q, ∑ j ∈ Q, f (a*i+b)*f (a*j+b) := by
    simp only [discrepancy,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  have row (i : F) (hi : i∈Q) :
      (∑ j ∈ Q, (∑ a : F, ∑ b : F, f (a*i+b)*f (a*j+b))) =
      (Fintype.card F:ℝ)*(∑ b : F, (f b)^2) := by simp [cross f hf,hi]
  have allsum : ∑ a : F, ∑ b : F, (discrepancy f Q a b)^2 =
      (Q.card:ℝ)*((Fintype.card F:ℝ)*(∑ x : F, (f x)^2)) := by
    calc
      _ = ∑ a : F, ∑ b : F, ∑ i ∈ Q, ∑ j ∈ Q, f (a*i+b)*f (a*j+b) := by simp_rw [expand]
      _ = ∑ i ∈ Q, ∑ j ∈ Q, ∑ a : F, ∑ b : F, f (a*i+b)*f (a*j+b) := by
        conv_lhs => enter [2,a]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => enter [2,a]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_congr rfl row]; simp
  have zero : ∑ b : F, (discrepancy f Q 0 b)^2 = (Q.card:ℝ)^2*(∑ b : F, (f b)^2) := by
    simp only [discrepancy,zero_mul,zero_add,sum_const,nsmul_eq_mul,mul_pow,Finset.mul_sum]
  have removed := Finset.sum_erase_add univ (fun a : F => ∑ b : F, (discrepancy f Q a b)^2)
    (mem_univ (0:F))
  rw [allsum,zero] at removed
  linarith only [removed]

#print axioms variance
end AffineOrbitVariance
