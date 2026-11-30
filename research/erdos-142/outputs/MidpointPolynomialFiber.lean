import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic

/-! Common polynomial fibres over finite fields with a proper three-term row at every centre. -/

namespace MidpointPolynomialFiber

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] {d k : ℕ}

/-- A zero at the origin and degree sum below the dimension force another common zero. -/
theorem nonzero_common_zero [Fintype K] (p : ℕ) [CharP K p] (hp : 1 < p)
    {I : Type*} [Fintype I] (f : I → MvPolynomial (Fin d) K)
    (hdeg : (∑ i, (f i).totalDegree) < d) (hzero : ∀ i, eval 0 (f i) = 0) :
    ∃ v : Fin d → K, v ≠ 0 ∧ ∀ i, eval v (f i) = 0 := by
  classical
  by_contra! hall
  let Z := {v : Fin d → K // ∀ i, eval v (f i) = 0}
  let z : Z := ⟨0, hzero⟩
  let : Unique Z := {
    default := z
    uniq := fun y => Subtype.ext (by
      by_contra h
      obtain ⟨i, hi⟩ := hall y.1 h
      exact hi (y.2 i)) }
  have hdiv : p ∣ Fintype.card Z :=
    char_dvd_card_solutions_of_fintype_sum_lt p (f := f) (by simpa using hdeg)
  rw [Fintype.card_unique] at hdiv
  have := Nat.dvd_one.mp hdiv
  omega

private theorem ends_ne (htwo : (2 : K) ≠ 0) (x v : Fin d → K) (hv : v ≠ 0) :
    x - v ≠ x + v := by
  intro eqn
  apply hv
  funext i
  have eqi := congrFun eqn i
  change x i - v i = x i + v i at eqi
  have hh : 2 * v i = 0 := by linear_combination -eqi
  exact (mul_eq_zero.mp hh).resolve_left htwo

/-- Applies to any joint hash whose two endpoint equalities follow from the supplied
zero certificates. For the concrete quadratic hashes below we construct the certificates. -/
theorem centered_fiber [Fintype K] (p : ℕ) [CharP K p] (hp : 1 < p) (htwo : (2 : K) ≠ 0)
    {I H : Type*} [Fintype I] (F : (Fin d → K) → H) (x : Fin d → K)
    (f : I → MvPolynomial (Fin d) K) (hdeg : (∑ i, (f i).totalDegree) < d)
    (hzero : ∀ i, eval 0 (f i) = 0)
    (encode : ∀ v, (∀ i, eval v (f i) = 0) → F (x-v) = F x ∧ F (x+v) = F x) :
    ∃ v : Fin d → K, v ≠ 0 ∧ x-v ≠ x+v ∧
      (x-v)+(x+v) = x+x ∧ F (x-v) = F x ∧ F (x+v) = F x := by
  obtain ⟨v,hv,he⟩ := nonzero_common_zero p hp f hdeg hzero
  exact ⟨v,hv,ends_ne htwo x v hv,by abel,encode v he⟩

def lin (a x : Fin d → K) : K := ∑ i, a i * x i

def bil (q : Fin d → Fin d → K) (x y : Fin d → K) : K :=
  ∑ i, ∑ j, q i j * x i * y j

/-- All constant, linear, square and cross terms are allowed, with any coefficient
matrix, including degenerate or nonsymmetric matrices. -/
def hash (c : K) (a : Fin d → K) (q : Fin d → Fin d → K) (x : Fin d → K) : K :=
  c + lin a x + bil q x x

private noncomputable def evenPoly (q : Fin d → Fin d → K) : MvPolynomial (Fin d) K :=
  ∑ i, ∑ j, C (q i j) * X i * X j

private noncomputable def oddPoly (a : Fin d → K) (q : Fin d → Fin d → K) (x : Fin d → K) :
    MvPolynomial (Fin d) K :=
  (∑ i, C (a i) * X i) + (∑ i, ∑ j, C (q i j * x i) * X j) +
    (∑ i, ∑ j, C (q i j) * X i * C (x j))

private theorem eval_even (q : Fin d → Fin d → K) (v : Fin d → K) :
    eval v (evenPoly q) = bil q v v := by
  simp [evenPoly, bil]

private theorem eval_odd (a : Fin d → K) (q : Fin d → Fin d → K) (x v : Fin d → K) :
    eval v (oddPoly a q x) = lin a v + bil q x v + bil q v x := by
  simp [oddPoly, lin, bil]

private theorem deg_even (q : Fin d → Fin d → K) : (evenPoly q).totalDegree ≤ 2 := by
  unfold evenPoly
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  calc
    _ ≤ (C (q i j) * X i : MvPolynomial (Fin d) K).totalDegree + (X j : MvPolynomial (Fin d) K).totalDegree := totalDegree_mul _ _
    _ ≤ ((C (q i j) : MvPolynomial (Fin d) K).totalDegree + (X i : MvPolynomial (Fin d) K).totalDegree) + (X j : MvPolynomial (Fin d) K).totalDegree := by gcongr; apply totalDegree_mul
    _ = 2 := by simp

private theorem deg_odd (a : Fin d → K) (q : Fin d → Fin d → K) (x : Fin d → K) :
    (oddPoly a q x).totalDegree ≤ 1 := by
  have lc (z : K) (i : Fin d) : (C z * X i : MvPolynomial (Fin d) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  unfold oddPoly
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact totalDegree_finsetSum_le fun i _ => lc _ i
    · exact totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => lc _ j
  · apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simpa using lc (q i j) i)

private theorem bil_add_left (q : Fin d → Fin d → K) (x y z : Fin d → K) :
    bil q (x+y) z = bil q x z + bil q y z := by
  simp [bil, mul_add, add_mul, Finset.sum_add_distrib]

private theorem bil_add_right (q : Fin d → Fin d → K) (x y z : Fin d → K) :
    bil q x (y+z) = bil q x y + bil q x z := by
  simp [bil, mul_add, Finset.sum_add_distrib]

private theorem hash_plus (c : K) (a : Fin d → K) (q : Fin d → Fin d → K) (x v : Fin d → K) :
    hash c a q (x+v) = hash c a q x + eval v (oddPoly a q x) + eval v (evenPoly q) := by
  simp [hash, eval_odd, eval_even, lin, mul_add, Finset.sum_add_distrib, bil_add_left, bil_add_right]
  ring

private theorem hash_minus (c : K) (a : Fin d → K) (q : Fin d → Fin d → K) (x v : Fin d → K) :
    hash c a q (x-v) = hash c a q x - eval v (oddPoly a q x) + eval v (evenPoly q) := by
  rw [sub_eq_add_neg, hash_plus]
  simp [eval_even, eval_odd, lin, bil, Finset.sum_neg_distrib]
  ring

/-- Every point of every joint fibre of k explicit quadratic polynomials over an
odd finite field is the centre of a nonconstant progression as soon as 3*k < d. -/
theorem quadratic_fiber [Fintype K] (p : ℕ) [CharP K p] (hp : 1 < p) (htwo : (2:K) ≠ 0)
    (c : Fin k → K) (a : Fin k → Fin d → K) (q : Fin k → Fin d → Fin d → K)
    (x : Fin d → K) (dimension : 3*k < d) :
    ∃ v : Fin d → K, v ≠ 0 ∧ x-v ≠ x+v ∧
      (x-v)+(x+v) = x+x ∧
      (∀ i, hash (c i) (a i) (q i) (x-v) = hash (c i) (a i) (q i) x) ∧
      (∀ i, hash (c i) (a i) (q i) (x+v) = hash (c i) (a i) (q i) x) := by
  classical
  let f : Fin k ⊕ Fin k → MvPolynomial (Fin d) K :=
    Sum.elim (fun i => oddPoly (a i) (q i) x) (fun i => evenPoly (q i))
  have hd : (∑ i, (f i).totalDegree) < d := by
    rw [Fintype.sum_sum_type]
    apply lt_of_le_of_lt _ dimension
    calc
      _ ≤ (∑ _ : Fin k, 1) + (∑ _ : Fin k, 2) :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ => deg_odd (a i) (q i) x)
          (Finset.sum_le_sum fun i _ => deg_even (q i))
      _ = 3*k := by simp; omega
  have hz : ∀ i, eval 0 (f i) = 0 := by
    intro i
    cases i <;> simp [f, oddPoly, evenPoly]
  obtain ⟨v,hv,hf⟩ := nonzero_common_zero p hp f hd hz
  refine ⟨v,hv,ends_ne htwo x v hv,by abel,?_,?_⟩ <;> intro i
  · rw [hash_minus, show eval v (oddPoly (a i) (q i) x)=0 from hf (.inl i),
        show eval v (evenPoly (q i))=0 from hf (.inr i), sub_zero, add_zero]
  · rw [hash_plus, show eval v (oddPoly (a i) (q i) x)=0 from hf (.inl i),
        show eval v (evenPoly (q i))=0 from hf (.inr i), add_zero, add_zero]

/-- A filter accepting an arbitrary union of whole quadratic hash fibres inherits
a proper progression through each accepted point. -/
theorem quadratic_selection [Fintype K] (p : ℕ) [CharP K p] (hp : 1 < p)
    (htwo : (2:K) ≠ 0)
    (c : Fin k → K) (a : Fin k → Fin d → K) (q : Fin k → Fin d → Fin d → K)
    (accept : (Fin k → K) → Prop) (x : Fin d → K)
    (selected : accept (fun i => hash (c i) (a i) (q i) x)) (dimension : 3*k < d) :
    ∃ v : Fin d → K, v ≠ 0 ∧ x-v ≠ x+v ∧ (x-v)+(x+v) = x+x ∧
      accept (fun i => hash (c i) (a i) (q i) (x-v)) ∧
      accept (fun i => hash (c i) (a i) (q i) (x+v)) := by
  obtain ⟨v,hv,ends,mid,hm,hp'⟩ := quadratic_fiber p hp htwo c a q x dimension
  exact ⟨v,hv,ends,mid,(funext hm).symm ▸ selected,(funext hp').symm ▸ selected⟩

#print axioms nonzero_common_zero
#print axioms centered_fiber
#print axioms quadratic_fiber
#print axioms quadratic_selection

end MidpointPolynomialFiber
