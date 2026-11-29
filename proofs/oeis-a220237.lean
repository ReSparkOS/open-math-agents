import OMAStatements.S_oeis_a220237

-- Problem: A220237, the Collatz trajectory of n sorted in increasing order; the first entry of each row is 1.
-- Credit: @ReSparkOS
-- If the trajectory of n reaches 1, then 1 is in the row; every iterate of a positive number is positive;
-- so after sorting, the first entry is 1.

namespace OMA.A220237Proof

theorem step_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ OMA.S_oeis_a220237.collatzStep x := by
  unfold OMA.S_oeis_a220237.collatzStep
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    omega
  · omega

theorem iter_pos {x : ℕ} (hx : 1 ≤ x) (j : ℕ) : 1 ≤ OMA.S_oeis_a220237.collatzStep^[j] x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

theorem head_one (l : List ℕ) (h1 : 1 ∈ l) (hge : ∀ x ∈ l, 1 ≤ x) :
    (l.mergeSort (fun a b => decide (a ≤ b)))[0]? = some 1 := by
  have hperm := List.mergeSort_perm l (fun a b => decide (a ≤ b))
  have hs := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have h1' : 1 ∈ l.mergeSort (fun a b => decide (a ≤ b)) := hperm.mem_iff.mpr h1
  have hge' : ∀ x ∈ l.mergeSort (fun a b => decide (a ≤ b)), 1 ≤ x :=
    fun x hx => hge x (hperm.mem_iff.mp hx)
  revert hs h1' hge'
  generalize l.mergeSort (fun a b => decide (a ≤ b)) = L
  intro hs h1' hge'
  cases L with
  | nil => simp at h1'
  | cons a rest =>
    have ha : 1 ≤ a := hge' a (by simp)
    have hle : a ≤ 1 := by
      rcases List.mem_cons.mp h1' with h | h
      · omega
      · have := (List.pairwise_cons.mp hs).1 1 h
        simpa using this
    simp [le_antisymm hle ha]

end OMA.A220237Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a220237.main := by
  intro hC n hn
  have h : ∃ k : ℕ, OMA.S_oeis_a220237.collatzStep^[k] n = 1 := hC n (by omega)
  have h1 : 1 ∈ OMA.S_oeis_a220237.trajectory n h := by
    unfold OMA.S_oeis_a220237.trajectory
    rw [List.mem_map]
    exact ⟨Nat.find h, List.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec h⟩
  have hge : ∀ x ∈ OMA.S_oeis_a220237.trajectory n h, 1 ≤ x := by
    intro x hx
    unfold OMA.S_oeis_a220237.trajectory at hx
    rw [List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact OMA.A220237Proof.iter_pos hn j
  unfold OMA.S_oeis_a220237.T OMA.S_oeis_a220237.row
  rw [if_pos ⟨hn, le_refl 1⟩, dif_pos h]
  simpa using OMA.A220237Proof.head_one _ h1 hge
