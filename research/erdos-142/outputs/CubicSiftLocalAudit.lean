import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Exact finite counting for the index-three subgroup example.
The ordered progression count includes step zero. -/

namespace CubicSiftLocalAudit

open scoped BigOperators Classical
open Finset

variable {G : Type*}

/-- The copy of a set in the zero fibre of the order-three quotient. -/
noncomputable def fiber (A : Finset G) : Finset (G × ZMod 3) :=
  A ×ˢ {0}

@[simp] theorem mem_fiber (A : Finset G) (x : G) (i : ZMod 3) :
    (x,i) ∈ fiber A ↔ x ∈ A ∧ i = 0 := by simp [fiber, eq_comm]

@[simp] theorem card_fiber (A : Finset G) : (fiber A).card = A.card := by
  simp [fiber]

theorem index_three [Fintype G] : Fintype.card (G × ZMod 3) = 3 * Fintype.card G := by
  simp [Fintype.card_prod, Nat.mul_comm]

variable [Fintype G] [AddCommGroup G]

/-- Number of ordered pairs x, x+t in A. -/
noncomputable def pair (A : Finset G) (x t : G) : ℕ :=
  if x ∈ A ∧ x+t ∈ A then 1 else 0

noncomputable def overlap (A : Finset G) (t : G) : ℕ :=
  ∑ x : G, pair A x t

/-- Autocorrelation of the mean-one indicator, with uniform probability measure. -/
noncomputable def R (A : Finset G) (t : G) : ℝ :=
  (Fintype.card G : ℝ) * overlap A t / (A.card : ℝ)^2

/-- The indicator divided by the ambient density of A. -/
noncomputable def normalizedIndicator (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / A.card else 0

theorem normalized_indicator_mean (A : Finset G) (hA : A.Nonempty) :
    (∑ x : G, normalizedIndicator A x) / Fintype.card G = (1 : ℝ) := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [normalizedIndicator, ha, hg, div_eq_mul_inv, mul_comm]

/-- Agreement with the actual uniform average of the two normalized indicators. -/
theorem uniform_indicator_correlation (A : Finset G) (hA : A.Nonempty) (t : G) :
    (∑ x : G, normalizedIndicator A x * normalizedIndicator A (x+t)) / Fintype.card G =
      R A t := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have site (x : G) : normalizedIndicator A x * normalizedIndicator A (x+t) =
      ((Fintype.card G : ℝ) / A.card)^2 * (pair A x t : ℝ) := by
    by_cases hx : x ∈ A <;> by_cases hxt : x+t ∈ A <;>
      simp [normalizedIndicator, pair, hx, hxt, sq]
  simp_rw [site]
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  change _ * (overlap A t : ℝ) / (Fintype.card G : ℝ) = _
  unfold R
  field_simp [ha, hg]

omit [AddCommGroup G] in
theorem relative_density_fiber (A : Finset G) :
    ((fiber A).card : ℝ) / (fiber (univ : Finset G)).card =
      (A.card : ℝ) / Fintype.card G := by simp

omit [AddCommGroup G] in
/-- Every coset of the subgroup has either the original relative density or zero. -/
theorem card_in_tag_coset (A : Finset G) (j : ZMod 3) :
    ((fiber A) ∩ ((univ : Finset G) ×ˢ {j})).card = if j = 0 then A.card else 0 := by
  have hs : (fiber A) ∩ ((univ : Finset G) ×ˢ {j}) =
      if j = 0 then fiber A else ∅ := by
    ext ⟨x,i⟩
    by_cases hj : j = 0
    · simp [hj, fiber]
    · simp [hj, fiber]
      aesop
  rw [hs]
  by_cases hj : j = 0 <;> simp [hj]

omit [Fintype G] in
private theorem pair_tag (A : Finset G) (x t : G) (i j : ZMod 3) :
    pair (fiber A) (x,i) (t,j) =
    if i = 0 then (if j = 0 then pair A x t else 0) else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [pair, hj, Prod.mk_add_mk]
  · simp [pair, hi]

theorem overlap_fiber (A : Finset G) (t : G) (j : ZMod 3) :
    overlap (fiber A) (t,j) = if j = 0 then overlap A t else 0 := by
  classical
  unfold overlap
  rw [Fintype.sum_prod_type]
  simp_rw [pair_tag]
  by_cases hj : j = 0 <;> simp [hj]

theorem autocorrelation_fiber (A : Finset G) (t : G) (j : ZMod 3) :
    R (fiber A) (t,j) = if j = 0 then 3 * R A t else 0 := by
  rw [R, overlap_fiber, card_fiber, index_three, Nat.cast_mul]
  by_cases hj : j = 0
  · simp [hj, R]
    ring
  · simp [hj]

theorem zero_tag_correlation (A : Finset G) (t : G) :
    R (fiber A) (t,0) = 3 * R A t := by simp [autocorrelation_fiber]

theorem other_tag_correlation (A : Finset G) (t : G) {j : ZMod 3} (hj : j ≠ 0) :
    R (fiber A) (t,j) = 0 := by simp [autocorrelation_fiber, hj]

/-- One for a labelled progression (x,x+d,x+d+d) in A, zero otherwise. -/
noncomputable def row (A : Finset G) (x d : G) : ℕ :=
  if x ∈ A ∧ x+d ∈ A ∧ x+d+d ∈ A then 1 else 0

/-- The exact number of ordered progressions in A. -/
noncomputable def rows (A : Finset G) : ℕ := ∑ x : G, ∑ d : G, row A x d

omit [Fintype G] in
theorem row_fiber (A : Finset G) (x d : G) (i j : ZMod 3) :
    row (fiber A) (x,i) (d,j) =
    if i = 0 then (if j = 0 then row A x d else 0) else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [row, hj, Prod.mk_add_mk]
  · simp [row, hi]

theorem ordered_progressions_preserved (A : Finset G) : rows (fiber A) = rows A := by
  classical
  unfold rows
  simp_rw [Fintype.sum_prod_type, row_fiber]
  simp [Finset.sum_ite_irrel]

end CubicSiftLocalAudit

#print axioms CubicSiftLocalAudit.autocorrelation_fiber
#print axioms CubicSiftLocalAudit.normalized_indicator_mean
#print axioms CubicSiftLocalAudit.uniform_indicator_correlation
#print axioms CubicSiftLocalAudit.relative_density_fiber
#print axioms CubicSiftLocalAudit.card_in_tag_coset
#print axioms CubicSiftLocalAudit.ordered_progressions_preserved
