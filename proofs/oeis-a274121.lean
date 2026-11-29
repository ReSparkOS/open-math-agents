import OMAStatements.S_oeis_a274121

-- Problem: A274121, under de Polignac's conjecture every k >= 1 occurs infinitely often.
-- Credit: @ReSparkOS
-- For each even g > 0 the indices i with gap i = g form an infinite set; its k-th element (Nat.nth, index k - 1)
-- has exactly k indices j <= i with gap j = g, so its occurrence is k. Different g give different indices
-- (the gap there is g), and there are infinitely many even g > 0.

theorem OMA.solution : type_of% @OMA.S_oeis_a274121.main := by
  intro hP k hk
  have key : ∀ g : ℕ, 0 < g → Even g →
      OMA.S_oeis_a274121.occurrence (Nat.nth (fun j => OMA.S_oeis_a274121.gap j = g) (k - 1)) = k ∧
      OMA.S_oeis_a274121.gap (Nat.nth (fun j => OMA.S_oeis_a274121.gap j = g) (k - 1)) = g := by
    intro g hg he
    have hinf := hP g hg he
    have hmem : OMA.S_oeis_a274121.gap (Nat.nth (fun j => OMA.S_oeis_a274121.gap j = g) (k - 1)) = g :=
      Nat.nth_mem_of_infinite hinf (k - 1)
    refine ⟨?_, hmem⟩
    unfold OMA.S_oeis_a274121.occurrence
    rw [hmem, Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos hmem]
    omega
  have hE : {g : ℕ | 0 < g ∧ Even g}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * (n + 1))
    · intro a b h
      simp only at h
      omega
    · intro n
      exact ⟨by omega, ⟨n + 1, by ring⟩⟩
  have himg := hE.image (f := fun g => Nat.nth (fun j => OMA.S_oeis_a274121.gap j = g) (k - 1))
    (fun a ha b hb hab => by
      have h1 := (key a ha.1 ha.2).2
      have h2 := (key b hb.1 hb.2).2
      simp only at hab
      rw [hab] at h1
      exact h1.symm.trans h2)
  apply himg.mono
  rintro i ⟨g, hg, rfl⟩
  exact (key g hg.1 hg.2).1
