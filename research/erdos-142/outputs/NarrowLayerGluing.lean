import Mathlib.Tactic

/-! Two arithmetic steps in the wide/narrow gluing construction. The torus
midpoint condition in ordinary representatives means that the endpoints'
sum minus twice the middle is an integer. -/

namespace NarrowLayerGluing

/-- A lower endpoint and a narrow upper endpoint cannot have a narrow upper
middle. The widths are 1/2 and 1/6; all intervals are open. -/
theorem mixed_excludes_upper (lower upper middle : ℝ)
    (hl₀ : 0 < lower) (hl₁ : lower < 1/2)
    (hu₀ : 2/3 < upper) (hu₁ : upper < 5/6)
    (hm₀ : 2/3 < middle) (hm₁ : middle < 5/6) :
    ¬ ∃ n : ℤ, lower + upper - 2 * middle = n := by
  rintro ⟨n, hn⟩
  have h₁ : (-1 : ℝ) < n := by linarith
  have h₂ : (n : ℝ) < 0 := by linarith
  have h₃ : (-1 : ℤ) < n := by exact_mod_cast h₁
  have h₄ : n < (0 : ℤ) := by exact_mod_cast h₂
  omega

/-- A half-period lift is represented by (x+i)/2, with 0 ≤ i ≤ 1 integral.
If all three doubled coordinates are in a common interval of length < 1/2,
a modular row has equal endpoint tags and exact quadratic height gain. -/
theorem lift_coordinate (x y z lo hi : ℝ) (i j k n : ℤ)
    (hi₀ : 0 ≤ i) (hi₁ : i ≤ 1) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hz : lo ≤ z ∧ z ≤ hi)
    (width : hi - lo < 1/2)
    (carry : (x+i)/2 + (z+k)/2 - 2*((y+j)/2) = n) :
    x + z = 2*y ∧ i = k ∧
    x^2/2 + z^2/2 - 2*(y^2/2) = ((x+i)/2 - (z+k)/2)^2 := by
  let t : ℤ := 2*n - i - k + 2*j
  have heq : (t : ℝ) = x+z-2*y := by
    dsimp [t]
    push_cast
    linarith
  have h₁ : (-1 : ℝ) < t := by linarith [hx.1, hy.2, hz.1]
  have h₂ : (t : ℝ) < 1 := by linarith [hx.2, hy.1, hz.2]
  have ht₁ : (-1 : ℤ) < t := by exact_mod_cast h₁
  have ht₂ : t < (1 : ℤ) := by exact_mod_cast h₂
  have ht : t = 0 := by omega
  have mid : x+z = 2*y := by
    rw [ht] at heq
    norm_num at heq
    linarith
  have tags : i = k := by
    dsimp [t] at ht
    omega
  refine ⟨mid, tags, ?_⟩
  rw [tags, show y = (x+z)/2 by linarith]
  ring

/-- Summing the coordinate identity gives the gain in the square of the
ordinary Euclidean endpoint distance, including equal endpoints. -/
theorem lift_gain (d : ℕ) (x y z lo hi : Fin d → ℝ) (i j k n : Fin d → ℤ)
    (tags : ∀ a, (0 ≤ i a ∧ i a ≤ 1) ∧ (0 ≤ k a ∧ k a ≤ 1))
    (box : ∀ a, (lo a ≤ x a ∧ x a ≤ hi a) ∧
      (lo a ≤ y a ∧ y a ≤ hi a) ∧ (lo a ≤ z a ∧ z a ≤ hi a))
    (width : ∀ a, hi a - lo a < 1/2)
    (carry : ∀ a, (x a+i a)/2 + (z a+k a)/2 - 2*((y a+j a)/2) = n a) :
    (∑ a, (x a)^2/2) + (∑ a, (z a)^2/2) - 2*(∑ a, (y a)^2/2) =
    ∑ a, ((x a+i a)/2 - (z a+k a)/2)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact (lift_coordinate _ _ _ _ _ _ _ _ _ (tags a).1.1 (tags a).1.2
    (tags a).2.1 (tags a).2.2 (box a).1 (box a).2.1 (box a).2.2
    (width a) (carry a)).2.2

#print axioms mixed_excludes_upper
#print axioms lift_coordinate
#print axioms lift_gain

end NarrowLayerGluing
