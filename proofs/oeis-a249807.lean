import OMAStatements.S_oeis_a249807

-- Problem: A249807, under Hardy and Littlewood's Conjecture F every index has a term.
-- Credit: @ReSparkOS
-- Every running total t is at least 1. Conjecture F applied to m^2 + t (A = 1, B = 0, C = t: the gcd is 1,
-- A + B is odd, and the discriminant -4t is negative, so not a square) gives a prime m^2 + t with m > 0,
-- so the set of eligible squares is nonempty and the next term exists; the new total is again at least 1.

namespace OMA.A249807Proof

theorem step (hF : OMA.S_oeis_a249807.hardyLittlewoodF) (t : ℕ) (ht : 1 ≤ t) :
    (OMA.S_oeis_a249807.nextSquares t).Nonempty := by
  have h := (hF 1 0 (t : ℤ) one_pos (by simp) (by norm_num) (by
      rintro ⟨r, hr⟩
      have h1 : (0 : ℤ) ≤ r * r := mul_self_nonneg r
      have h2 : (1 : ℤ) ≤ t := by exact_mod_cast ht
      nlinarith)).1
  obtain ⟨p, hp, m, hm, hpm⟩ := h.nonempty
  refine ⟨m ^ 2, by positivity, ⟨m, by ring⟩, ?_⟩
  have e : t + m ^ 2 = p := by
    have : ((t + m ^ 2 : ℕ) : ℤ) = (p : ℤ) := by push_cast; linarith
    exact_mod_cast this
  rw [e]
  exact hp

theorem state_some (hF : OMA.S_oeis_a249807.hardyLittlewoodF) :
    ∀ n : ℕ, ∃ t s : ℕ, OMA.S_oeis_a249807.state n = some (t, s) ∧ 1 ≤ t := by
  intro n
  induction n with
  | zero => exact ⟨1, 1, rfl, le_refl 1⟩
  | succ n ih =>
    obtain ⟨t, s, hs, ht⟩ := ih
    have hne := step hF t ht
    obtain ⟨x, hx⟩ : ∃ x, OMA.S_oeis_a249807.nextTerm t = some x := by
      unfold OMA.S_oeis_a249807.nextTerm
      rw [dif_pos hne]
      exact ⟨_, rfl⟩
    refine ⟨t + x, x, ?_, by omega⟩
    rw [OMA.S_oeis_a249807.state, hs]
    simp [hx]

end OMA.A249807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a249807.main := by
  intro hF n
  obtain ⟨t, s, hs, -⟩ := OMA.A249807Proof.state_some hF n
  exact ⟨s, by simp [OMA.S_oeis_a249807.a, hs]⟩
