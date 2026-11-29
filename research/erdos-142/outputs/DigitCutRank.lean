import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! Each active digit has a witness in a basis of the suffix columns. This
bound applies to every field and every choice of nonzero support weights. -/
namespace DigitCutRank

open Finset Matrix Submodule
noncomputable section
variable {K P I S : Type*} [Field K] [Fintype P] [Fintype I] [Fintype S]

def supportRows (v : I → K) : Finset I := by
  classical exact univ.filter fun i => v i ≠ 0

def nextDigits (M : Matrix (P × I) S K) (p : P) : Finset I := by
  classical exact univ.filter fun i => ∃ z, M (p,i) z ≠ 0

/-- For one prefix, all active next digits are covered by the supports of
at most rank(M) suffix columns, even if many other prefixes occur in M. -/
theorem nextDigits_le (M : Matrix (P × I) S K) (p : P) (q : ℕ)
    (colBound : ∀ z, (supportRows (fun i => M (p,i) z)).card ≤ q) :
    (nextDigits M p).card ≤ M.rank * q := by
  classical
  obtain ⟨b,hsub,hcard,hspan,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range M.col)
  let covered (v : P × I → K) := supportRows (fun i => v (p,i))
  have cover : nextDigits M p ⊆ b.biUnion covered := by
    intro i hi
    obtain ⟨z,hz⟩ : ∃ z, M (p,i) z ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hn
    have zeros : ∀ v ∈ b, v (p,i) = 0 := by
      intro v hv
      by_contra h
      exact hn (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    have incl : span K (b : Set (P × I → K)) ≤
        LinearMap.ker (LinearMap.proj (R:=K) (φ:=fun _ : P × I => K) (p,i)) :=
      Submodule.span_le.mpr fun v hv => zeros v hv
    have target : M.col z ∈ span K (b : Set (P × I → K)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨z,rfl⟩
    exact hz (incl target)
  have size : ∀ v ∈ b, (covered v).card ≤ q := by
    intro v hv
    obtain ⟨z,rfl⟩ := hsub hv
    exact colBound z
  calc
    (nextDigits M p).card ≤ (b.biUnion covered).card := Finset.card_le_card cover
    _ ≤ ∑ v ∈ b, (covered v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ b, q := Finset.sum_le_sum size
    _ = M.rank * q := by simp [hcard,Matrix.rank_eq_finrank_span_cols]

#print axioms nextDigits_le

private theorem digit_fibre_le {m : ℕ} (U : Finset (Fin m)) {b d : ℕ}
    (hd : 0 < d) {A : Set ℕ} (ha : ThreeAPFree A)
    (placed : ∀ i ∈ U, b+d*i.val ∈ A) : U.card ≤ rothNumberNat m := by
  classical
  let V := U.image Fin.val
  have free : ThreeAPFree (V : Set ℕ) := by
    intro x hx y hy v hv eqn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
    have eq' : (b+d*i.val)+(b+d*l.val)=(b+d*j.val)+(b+d*j.val) := by
      have h := congrArg (fun x : ℕ => d*x) eqn
      simp only [Nat.mul_add] at h
      omega
    have h := ha (placed i hi) (placed j hj) (placed l hl) eq'
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  apply free.le_rothNumberNat V _ (Finset.card_image_of_injective _ Fin.val_injective)
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact i.isLt

/-- At a cut into place-value blocks every fixed prefix and suffix leaves
an ordinary arithmetic progression in the intervening digit. -/
theorem ap_free_nextDigits {m : ℕ} (M : Matrix (P × Fin m) S K) (p : P)
    (A : Set ℕ) (ha : ThreeAPFree A)
    (placements : ∀ z, ∃ b d : ℕ, 0 < d ∧
      ∀ i : Fin m, M (p,i) z ≠ 0 → b+d*i.val ∈ A) :
    (nextDigits M p).card ≤ M.rank * rothNumberNat m := by
  classical
  apply nextDigits_le
  intro z
  obtain ⟨b,d,hd,placed⟩ := placements z
  exact digit_fibre_le _ hd ha fun i hi => placed i (Finset.mem_filter.mp hi).2

#print axioms ap_free_nextDigits

/-- The number of occupied sites in any two-digit interval fibre is bounded
by the product of the two Roth numbers times the cut rank. -/
theorem two_digit_count {m n : ℕ} (M : Matrix (P × Fin m) (Fin n) K) (p : P)
    {A : Set ℕ} (ha : ThreeAPFree A) {b d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (placed : ∀ (i : Fin m) (j : Fin n), M (p,i) j ≠ 0 → b+d*(n*i.val+j.val) ∈ A) :
    ∑ i, (supportRows (fun j => M (p,i) j)).card ≤
      M.rank * rothNumberNat m * rothNumberNat n := by
  classical
  let row (i : Fin m) := supportRows (fun j => M (p,i) j)
  have top : (nextDigits M p).card ≤ M.rank * rothNumberNat m := by
    apply ap_free_nextDigits M p A ha
    intro j
    refine ⟨b+d*j.val,d*n,Nat.mul_pos hd hn,fun i hi => ?_⟩
    convert placed i j hi using 1
    ring
  have bottom i : (row i).card ≤ rothNumberNat n := by
    apply digit_fibre_le _ hd ha (b:=b+d*(n*i.val))
    intro j hj
    convert placed i j (Finset.mem_filter.mp hj).2 using 1
    ring
  calc
    ∑ i, (row i).card = ∑ i ∈ nextDigits M p, (row i).card := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j h'
      have hj : M (p,i) j ≠ 0 := (Finset.mem_filter.mp h').2
      exact h (by simpa [nextDigits] using (show ∃ z, M (p,i) z ≠ 0 from ⟨j,hj⟩))
    _ ≤ ∑ _i ∈ nextDigits M p, rothNumberNat n := Finset.sum_le_sum (fun i _ => bottom i)
    _ = (nextDigits M p).card * rothNumberNat n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ top

#print axioms two_digit_count
end
end DigitCutRank
