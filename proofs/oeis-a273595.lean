import OMAStatements.S_oeis_a273595

-- Problem: A273595, under the prime k-tuples conjecture q + p x + x^2 is prime for x = 0, ..., L - 1 for some q > 0.
-- Credit: @ReSparkOS
-- The shifts H = {p x + x^2 : x < L} are admissible: for every prime m the map x -> x^2 + p x on ZMod m is not
-- injective (0 and -p collide when m does not divide p, 1 and -1 when m = p > 2), so it is not surjective and misses
-- some residue r; then t = -r avoids every shift. The conjecture then gives q > 0 with every q + h prime.

namespace OMA.A273595Proof

theorem exists_missed (p m : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hm : m.Prime) :
    ∃ r : ZMod m, ∀ x : ZMod m, x ^ 2 + (p : ZMod m) * x ≠ r := by
  have := Fact.mk hm
  by_contra hcon
  push_neg at hcon
  have hsurj : Function.Surjective (fun x : ZMod m => x ^ 2 + (p : ZMod m) * x) := fun r => hcon r
  have hinj := (Finite.injective_iff_surjective).mpr hsurj
  by_cases hmp : m = p
  · subst hmp
    have h1 : (1 : ZMod m) ≠ -1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    apply h1
    apply hinj
    simp
  · have h0 : (0 : ZMod m) ≠ -(p : ZMod m) := by
      intro h
      have h2 : (p : ZMod m) = 0 := by linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact hmp ((Nat.prime_dvd_prime_iff_eq hm hp).mp h2)
    apply h0
    apply hinj
    simp only
    ring

end OMA.A273595Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a273595.main := by
  intro hT p hp hp2 L
  have hadm : ∀ m : ℕ, m.Prime → ∃ t : ℕ, ∀ h ∈ (Finset.range L).image (fun x => p * x + x ^ 2), ¬ m ∣ t + h := by
    intro m hm
    haveI := Fact.mk hm
    obtain ⟨r, hr⟩ := OMA.A273595Proof.exists_missed p m hp hp2 hm
    refine ⟨(-r).val, fun h hh hdvd => ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hh
    have hz : (((-r).val + (p * x + x ^ 2) : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    exact hr (x : ZMod m) (by linear_combination hz)
  obtain ⟨q, hq0, hq⟩ := hT _ hadm 0
  refine ⟨q, hq0, fun x hx => ?_⟩
  have := hq (p * x + x ^ 2) (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩)
  rwa [← add_assoc] at this
