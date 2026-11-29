import Mathlib.Tactic

/-! Orthogonal expansion of squares for a product of signed Bernoulli laws.
The real parameters can lie outside [0,1]. -/
namespace SignedBooleanSquares

open Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def bit (b : Bool) : ℝ := if b then 1 else 0
def atom (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t
def mass (q : I → ℝ) (x : I → Bool) := ∏ i, atom (q i) (x i)
def factor (q : I → ℝ) (S : Finset I) (i : I) (b : Bool) :=
  if i ∈ S then bit b - q i else 1
def centered (q : I → ℝ) (S : Finset I) (x : I → Bool) :=
  ∏ i, factor q S i (x i)
def variance (q : I → ℝ) (S : Finset I) := ∏ i ∈ S, q i * (1-q i)

omit [Fintype I] in
private theorem coord (q : I → ℝ) (S T : Finset I) (i : I) :
    (∑ b : Bool, atom (q i) b * factor q S i b * factor q T i b) =
      if i∈S then (if i∈T then q i*(1-q i) else 0) else (if i∈T then 0 else 1) := by
  by_cases hs : i∈S <;> by_cases ht : i∈T <;>
    simp [atom,factor,bit,hs,ht] <;> ring

/-- Full orthogonality of the centered squarefree monomials for a signed
product law, even when a coordinate variance is negative. -/
theorem inner (q : I → ℝ) (S T : Finset I) :
    (∑ x : I → Bool, mass q x * centered q S x * centered q T x) =
      if S=T then variance q S else 0 := by
  classical
  have calcProd := Fintype.prod_sum (f:=fun (i : I) (b : Bool) =>
    atom (q i) b * factor q S i b * factor q T i b)
  simp only [mass,centered,← Finset.prod_mul_distrib]
  rw [←calcProd]
  simp_rw [coord]
  by_cases h : S = T
  · subst T
    rw [if_pos rfl]
    trans ∏ i, if i∈S then q i*(1-q i) else 1
    · apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [hi]
    · simp [variance]
  · rw [if_neg h]
    have diff : ∃ i, ¬(i∈S ↔ i∈T) := by
      by_contra! all
      exact h (Finset.ext all)
    obtain ⟨i,hi⟩ := diff
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hs : i∈S <;> by_cases ht : i∈T <;> simp_all

/-- Exact diagonal expansion of the squared polynomial. A quadratic in the
centered basis has coefficients supported on sets of cardinality at most two.
There is no positivity assumption on the signed product weights. -/
theorem signed_square (q : I → ℝ) (support : Finset (Finset I)) (a : Finset I → ℝ) :
    (∑ x : I → Bool, mass q x * (∑ S ∈ support, a S * centered q S x)^2) =
      ∑ S ∈ support, (a S)^2 * variance q S := by
  classical
  calc
    _ = ∑ x : I → Bool, ∑ S ∈ support, ∑ T ∈ support,
         a S*a T*(mass q x*centered q S x*centered q T x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = ∑ S ∈ support, ∑ T ∈ support, a S*a T *
          (∑ x : I → Bool, mass q x*centered q S x*centered q T x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [inner]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_eq_single S]
      · simp [pow_two]
      · intro T _ ne
        simp [ne.symm]
      · simp [hS]

def polynomial (support : Finset (Finset I)) (a : Finset I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ S ∈ support, a S * ∏ i ∈ S, x i

/-- Mixed derivative of a squarefree polynomial at q, including the value
of the polynomial itself when T is empty. -/
def coefficient (support : Finset (Finset I)) (a : Finset I → ℝ) (q : I → ℝ)
    (T : Finset I) : ℝ :=
  ∑ S ∈ support, if T ⊆ S then a S * (∏ i ∈ S \ T, q i) else 0

private theorem monomial_shift (q : I → ℝ) (x : I → Bool) (S : Finset I) :
    (∏ i ∈ S, bit (x i)) = ∑ T : Finset I,
      if T⊆S then (∏ i ∈ S \ T, q i) * centered q T x else 0 := by
  classical
  have h := Finset.prod_add (fun i : I => bit (x i)-q i) q S
  simp only [sub_add_cancel] at h
  rw [h,←Finset.sum_filter]
  apply Finset.sum_congr
  · ext T
    simp
  · intro T _
    rw [mul_comm]
    simp [centered,factor]

theorem polynomial_shift (q : I → ℝ) (support : Finset (Finset I))
    (a : Finset I → ℝ) (x : I → Bool) :
    polynomial support a (fun i => bit (x i)) =
      ∑ T : Finset I, coefficient support a q T * centered q T x := by
  classical
  simp only [polynomial, monomial_shift q x, coefficient,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : T⊆S <;> simp [h,mul_assoc]

/-- Squaring an arbitrary polynomial written in ordinary squarefree monomials
and evaluating it under signed product weights gives the derivative identity.
For quadratic polynomials the sum has only empty, singleton and pair terms. -/
theorem ordinary_square (q : I → ℝ) (support : Finset (Finset I)) (a : Finset I → ℝ) :
    (∑ x : I → Bool, mass q x * (polynomial support a (fun i => bit (x i)))^2) =
      ∑ T : Finset I, (coefficient support a q T)^2 * variance q T := by
  simp_rw [polynomial_shift q]
  exact signed_square q Finset.univ (coefficient support a q)

omit [Fintype I] in
theorem coefficient_empty (q : I → ℝ) (support : Finset (Finset I)) (a : Finset I → ℝ) :
    coefficient support a q ∅ = polynomial support a q := by simp [coefficient,polynomial]

omit [Fintype I] in
theorem coefficient_vanishes {k : ℕ} (q : I → ℝ) {support : Finset (Finset I)}
    (degree : ∀ S ∈ support, S.card ≤ k) (a : Finset I → ℝ) {T : Finset I}
    (large : k < T.card) : coefficient support a q T = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  exact if_neg (fun inc => (Nat.not_le_of_lt large) ((Finset.card_le_card inc).trans (degree S hS)))

private theorem lower_entry (u x y : ℝ) :
    -(|u| * (x^2+y^2)) ≤ 2 * (u*x*y) := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sq_nonneg (x-y))]

omit [DecidableEq I] in
/-- A symmetric perturbation with uniformly bounded absolute row sums
costs at most R times the squared coefficient norm. -/
theorem gram_loss (A : I → I → ℝ) (v : I → ℝ) {R : ℝ}
    (sym : ∀ i j, A i j = A j i) (rows : ∀ i, (∑ j, |A i j|) ≤ R) :
    -(R * ∑ i, (v i)^2) ≤ ∑ i, ∑ j, A i j * v i * v j := by
  classical
  have bounds : (∑ i, ∑ j, |A i j| * (v i)^2) ≤ R * ∑ i, (v i)^2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)
  have reverse : (∑ i, ∑ j, |A i j| * (v j)^2) = ∑ i, ∑ j, |A i j| * (v i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
  have both := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lower_entry (A i j) (v i) (v j)))
  simp only [mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at both
  linarith only [bounds,reverse,both]

omit [DecidableEq I] in
/-- Bounding the number and magnitude of nonzero entries gives the row-sum
bound, with no restrictions on the signs of entries. -/
theorem sparse_gram_loss (A : I → I → ℝ) (v : I → ℝ) (nbr : I → Finset I)
    {K : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (sym : ∀ i j, A i j = A j i) (cover : ∀ i j, j ∉ nbr i → A i j=0)
    (size : ∀ i, (nbr i).card ≤ K) (entry : ∀ i j, |A i j| ≤ M) :
    -((K:ℝ)*M * ∑ i, (v i)^2) ≤ ∑ i, ∑ j, A i j * v i * v j := by
  apply gram_loss A v sym
  intro i
  calc
    _ = ∑ j ∈ nbr i, |A i j| :=
      (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [cover i j hj])).symm
    _ ≤ ∑ _j ∈ nbr i, M := Finset.sum_le_sum (fun j _ => entry i j)
    _ = ((nbr i).card:ℝ)*M := by simp
    _ ≤ (K:ℝ)*M := mul_le_mul_of_nonneg_right (by exact_mod_cast size i) hM

#print axioms inner
#print axioms signed_square
#print axioms ordinary_square
#print axioms coefficient_vanishes
#print axioms sparse_gram_loss
end
end SignedBooleanSquares
