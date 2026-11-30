import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Exact first moments of density, difference counts and ordered three-term
progressions under independent inhomogeneous Bernoulli site sampling. -/

open scoped BigOperators

namespace CubicSiftSamplingMeanAudit

variable {G : Type*} [Fintype G]

def bit (ω : G → Bool) (x : G) : ℝ := if ω x then 1 else 0

noncomputable def weight (θ : G → ℝ) (ω : G → Bool) : ℝ :=
  ∏ i, if ω i then θ i else 1 - θ i

noncomputable def expect (θ : G → ℝ) (F : (G → Bool) → ℝ) : ℝ := by
  classical exact ∑ ω, weight θ ω * F ω

noncomputable def density (ω : G → Bool) : ℝ :=
  (∑ x, bit ω x) / (Fintype.card G : ℝ)

noncomputable def diffCount [Add G] (t : G) (ω : G → Bool) : ℝ :=
  (∑ x, bit ω x * bit ω (x+t)) / (Fintype.card G : ℝ)

noncomputable def apCount [AddCommGroup G] (ω : G → Bool) : ℝ :=
  (∑ x, ∑ t, bit ω (x-t) * bit ω x * bit ω (x+t)) / (Fintype.card G : ℝ)^2

theorem weight_nonneg (θ : G → ℝ) (lo : ∀ x, 0 ≤ θ x) (hi : ∀ x, θ x ≤ 1)
    (ω : G → Bool) : 0 ≤ weight θ ω := by
  apply Finset.prod_nonneg; intro i _; split_ifs
  · exact lo i
  · exact sub_nonneg.mpr (hi i)

/-- The probability that all sites in a finite set are occupied factors exactly. -/
theorem joint (θ : G → ℝ) (S : Finset G) :
    expect θ (fun ω => ∏ x ∈ S, bit ω x) = ∏ x ∈ S, θ x := by
  classical
  let localWeight (i : G) (b : Bool) : ℝ := (if b then θ i else 1-θ i) *
    (if i ∈ S then (if b then 1 else 0) else 1)
  have point (ω : G → Bool) : weight θ ω * ∏ x ∈ S, bit ω x = ∏ i, localWeight i (ω i) := by
    rw [← Fintype.prod_ite_mem S (fun x => bit ω x),weight,← Finset.prod_mul_distrib]
    rfl
  have site (i : G) : (∑ b : Bool, localWeight i b) = if i ∈ S then θ i else 1 := by
    by_cases h : i ∈ S <;> simp [localWeight,h]
  unfold expect
  simp_rw [point]; rw [← Fintype.prod_sum]; simp_rw [site]; exact Fintype.prod_ite_mem S θ

theorem total_mass (θ : G → ℝ) : expect θ (fun _ => 1) = 1 := by
  simpa using joint θ ∅

theorem mean_bit (θ : G → ℝ) (x : G) : expect θ (fun ω => bit ω x) = θ x := by
  classical
  simpa using joint θ {x}

theorem mean_two (θ : G → ℝ) (x y : G) (h : x ≠ y) :
    expect θ (fun ω => bit ω x * bit ω y) = θ x * θ y := by
  classical
  simpa [h] using joint θ {x,y}

theorem mean_three (θ : G → ℝ) (x y z : G) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    expect θ (fun ω => bit ω x * bit ω y * bit ω z) = θ x * θ y * θ z := by
  classical
  simpa [hxy,hxz,hyz,mul_assoc] using joint θ {x,y,z}

private theorem expect_sum {I : Type*} [Fintype I] (θ : G → ℝ) (F : I → (G → Bool) → ℝ) :
    expect θ (fun ω => ∑ i, F i ω) = ∑ i, expect θ (F i) := by
  classical
  unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

private theorem expect_div (θ : G → ℝ) (F : (G → Bool) → ℝ) (d : ℝ) :
    expect θ (fun ω => F ω / d) = expect θ F / d := by
  classical
  unfold expect; simp_rw [← mul_div_assoc]; rw [Finset.sum_div]

theorem mean_density (θ : G → ℝ) : expect θ density = (∑ x, θ x) / (Fintype.card G : ℝ) := by
  unfold density; rw [expect_div,expect_sum]; simp_rw [mean_bit]

theorem mean_diff [AddCommGroup G] (θ : G → ℝ) (t : G) (ht : t ≠ 0) :
    expect θ (diffCount t) = (∑ x, θ x * θ (x+t)) / (Fintype.card G : ℝ) := by
  unfold diffCount; rw [expect_div,expect_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ => mean_two θ x (x+t) (by simpa using ht)

omit [Fintype G] in
private theorem bit_cube (ω : G → Bool) (x : G) : bit ω x*bit ω x*bit ω x = bit ω x := by
  unfold bit; split_ifs <;> norm_num

/-- The exact extra term is the correction θ−θ³ at each constant progression. -/
theorem mean_ap [AddCommGroup G] (θ : G → ℝ)
    (doubling : Function.Injective (fun t : G => t+t)) : expect θ apCount =
      ((∑ x, ∑ t, θ (x-t) * θ x * θ (x+t)) + (∑ x, (θ x - (θ x)^3))) /
        (Fintype.card G : ℝ)^2 := by
  classical
  have point (x t : G) : expect θ (fun ω => bit ω (x-t)*bit ω x*bit ω (x+t)) =
      θ (x-t)*θ x*θ (x+t) + if t=0 then θ x - (θ x)^3 else 0 := by
    by_cases ht : t = 0
    · subst t; simp only [sub_zero,add_zero,bit_cube,mean_bit,if_true]; ring
    · rw [if_neg ht,add_zero]; apply mean_three
      · exact fun h => ht (by abel_nf at h; simpa using h)
      · intro h; apply ht; apply doubling; simp only [add_zero]; abel_nf at h ⊢; grind
      · simpa using ht
  unfold apCount
  rw [expect_div,expect_sum]
  congr 1
  simp_rw [expect_sum,point,Finset.sum_add_distrib]
  simp

theorem mean_ap_le [AddCommGroup G] (θ : G → ℝ) (lo : ∀ x, 0 ≤ θ x)
    (doubling : Function.Injective (fun t : G => t+t)) : expect θ apCount ≤
      ((∑ x, ∑ t, θ (x-t)*θ x*θ (x+t)) + (∑ x, θ x)) / (Fintype.card G : ℝ)^2 := by
  rw [mean_ap θ doubling]; gcongr
  exact sub_le_self _ (pow_nonneg (lo _) _)

end CubicSiftSamplingMeanAudit

#print axioms CubicSiftSamplingMeanAudit.weight_nonneg
#print axioms CubicSiftSamplingMeanAudit.total_mass
#print axioms CubicSiftSamplingMeanAudit.joint
#print axioms CubicSiftSamplingMeanAudit.mean_density
#print axioms CubicSiftSamplingMeanAudit.mean_diff
#print axioms CubicSiftSamplingMeanAudit.mean_ap
#print axioms CubicSiftSamplingMeanAudit.mean_ap_le
