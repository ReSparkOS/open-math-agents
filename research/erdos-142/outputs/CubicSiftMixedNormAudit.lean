import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Weighted finite triangle inequality used to pull the inner square-root
norm through a nonnegative kernel sum. The matrix may have signed entries. -/

namespace CubicSiftMixedNormAudit

private theorem weighted_add {Y : Type*} [Fintype Y] (ν f g : Y → ℝ)
    (hν : ∀ y, 0 ≤ ν y) :
    Real.sqrt (∑ y, ν y*(f y+g y)^2) ≤
      Real.sqrt (∑ y, ν y*(f y)^2) + Real.sqrt (∑ y, ν y*(g y)^2) := by
  have hcross := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => Real.sqrt (ν y)*f y) (fun y => Real.sqrt (ν y)*g y)
  simp only [mul_pow,Real.sq_sqrt (hν _)] at hcross
  simp_rw [show ∀ y, Real.sqrt (ν y)*f y*(Real.sqrt (ν y)*g y) =
      ν y*f y*g y by
        intro y
        calc
          _ = (Real.sqrt (ν y))^2*f y*g y := by ring
          _ = _ := by rw [Real.sq_sqrt (hν y)]] at hcross
  have hf : 0 ≤ ∑ y, ν y*(f y)^2 := Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (sq_nonneg _)
  have hg : 0 ≤ ∑ y, ν y*(g y)^2 := Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (sq_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  simp_rw [show ∀ y, ν y*(f y+g y)^2 =
    ν y*(f y)^2 + (2*(ν y*f y*g y)) + ν y*(g y)^2 by intro; ring]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  nlinarith only [hcross, Real.sq_sqrt hf, Real.sq_sqrt hg]

private theorem weighted_scale {Y : Type*} [Fintype Y] (ν f : Y → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (∑ y, ν y*(c*f y)^2) = c * Real.sqrt (∑ y, ν y*(f y)^2) := by
  simp_rw [show ∀ y, ν y*(c*f y)^2 = c^2*(ν y*(f y)^2) by intro; ring]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

theorem weighted_l2_triangle {X Y : Type*} [Fintype X] [Fintype Y]
    (h : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) (hh : ∀ x, 0 ≤ h x) (hν : ∀ y, 0 ≤ ν y) :
    Real.sqrt (∑ y, ν y*(∑ x, h x*f x y)^2) ≤
      ∑ x, h x*Real.sqrt (∑ y, ν y*(f x y)^2) := by
  classical
  suffices H : ∀ s : Finset X,
      Real.sqrt (∑ y, ν y*(∑ x ∈ s, h x*f x y)^2) ≤
        ∑ x ∈ s, h x*Real.sqrt (∑ y, ν y*(f x y)^2) from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    apply (weighted_add ν (fun y => h x*f x y) (fun y => ∑ t ∈ s, h t*f t y) hν).trans
    rw [weighted_scale ν (f x) (h x) (hh x)]
    exact add_le_add le_rfl ih

end CubicSiftMixedNormAudit

#print axioms CubicSiftMixedNormAudit.weighted_l2_triangle
