import OMAStatements.S_oeis_a342701

-- Problem: A342701, for even n > 0 there are k1 < k2 with phi(n + k) = phi(k) (under Dickson's conjecture).
-- Credit: @ReSparkOS
-- The forms 2 phi(n) u + 1 and phi(n) u + 1 both equal 1 at u = 0, so they are admissible and Dickson gives
-- infinitely many u with P = 2 phi(n) u + 1 and Q = phi(n) u + 1 prime. Take u > 2n and k = n P. Then
-- n + k = 2n Q, and since n is even phi(2n) = 2 phi(n), so phi(n + k) = 2 phi(n) (Q - 1) = 2 phi(n)^2 u
-- = phi(n) (P - 1) = phi(k). Two such u give k1 < k2.

namespace OMA.A342701Proof

theorem key (n u : ℕ) (hn : 0 < n) (he : Even n) (hu : 2 * n < u)
    (hP : (2 * Nat.totient n * u + 1).Prime) (hQ : (Nat.totient n * u + 1).Prime) :
    Nat.totient (n + n * (2 * Nat.totient n * u + 1)) = Nat.totient (n * (2 * Nat.totient n * u + 1)) := by
  have ht : 1 ≤ Nat.totient n := Nat.totient_pos.mpr hn
  have hQbig : 2 * n < Nat.totient n * u + 1 := by nlinarith
  have hPbig : n < 2 * Nat.totient n * u + 1 := by nlinarith
  have hcopP : Nat.Coprime n (2 * Nat.totient n * u + 1) :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hP).mpr (fun h => by
      have := Nat.le_of_dvd hn h; omega)))
  have hcopQ : Nat.Coprime (2 * n) (Nat.totient n * u + 1) :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ).mpr (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)))
  have h2n : Nat.totient (2 * n) = 2 * Nat.totient n :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp he)
  have e : n + n * (2 * Nat.totient n * u + 1) = (2 * n) * (Nat.totient n * u + 1) := by ring
  rw [e, Nat.totient_mul hcopQ, Nat.totient_mul hcopP, h2n, Nat.totient_prime hP, Nat.totient_prime hQ]
  simp only [Nat.add_sub_cancel]
  ring

end OMA.A342701Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a342701.main := by
  intro hD n hn he
  have hinf := hD 2 ![2 * (Nat.totient n : ℤ), (Nat.totient n : ℤ)] ![1, 1]
    (fun i => by
      have ht : (1 : ℤ) ≤ Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn
      fin_cases i <;> simp <;> omega)
    (fun p hp => ⟨0, by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Nat.cast_zero, mul_zero, zero_add, mul_one]
      intro h
      have h' : p ∣ 1 := by exact_mod_cast h
      exact hp.ne_one (Nat.dvd_one.mp h')⟩)
  have prime_of : ∀ u ∈ {n_1 : ℕ | ∀ i, 0 < (![2 * (Nat.totient n : ℤ), (Nat.totient n : ℤ)] : Fin 2 → ℤ) i * n_1 +
      (![1, 1] : Fin 2 → ℤ) i ∧ ((![2 * (Nat.totient n : ℤ), (Nat.totient n : ℤ)] : Fin 2 → ℤ) i * n_1 +
      (![1, 1] : Fin 2 → ℤ) i).natAbs.Prime},
      (2 * Nat.totient n * u + 1).Prime ∧ (Nat.totient n * u + 1).Prime := by
    intro u hu
    have h0 := (hu 0).2
    have h1 := (hu 1).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    have e0 : (2 * (Nat.totient n : ℤ) * (u : ℤ) + 1) = ((2 * Nat.totient n * u + 1 : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((Nat.totient n : ℤ) * (u : ℤ) + 1) = ((Nat.totient n * u + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e0, Int.natAbs_natCast] at h0
    rw [e1, Int.natAbs_natCast] at h1
    exact ⟨h0, h1⟩
  obtain ⟨u1, hu1, hu1b⟩ := hinf.exists_gt (2 * n)
  obtain ⟨u2, hu2, hu2b⟩ := hinf.exists_gt u1
  obtain ⟨hP1, hQ1⟩ := prime_of u1 hu1
  obtain ⟨hP2, hQ2⟩ := prime_of u2 hu2
  refine ⟨n * (2 * Nat.totient n * u1 + 1), n * (2 * Nat.totient n * u2 + 1), by positivity, ?_,
    OMA.A342701Proof.key n u1 hn he hu1b hP1 hQ1,
    OMA.A342701Proof.key n u2 hn he (by omega) hP2 hQ2⟩
  have ht : 1 ≤ Nat.totient n := Nat.totient_pos.mpr hn
  have : 2 * Nat.totient n * u1 < 2 * Nat.totient n * u2 := Nat.mul_lt_mul_of_pos_left hu2b (by omega)
  exact Nat.mul_lt_mul_of_pos_left (by omega) hn
