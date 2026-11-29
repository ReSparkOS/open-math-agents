import OMAStatements.S_oeis_a385124

-- Problem: A385124, numbers k with exactly 7 primes between 30k and 30k + 30, is infinite under Dickson's conjecture.
-- Credit: @ReSparkOS
-- The seven forms 210 m + c, c in {1, 11, 13, 17, 19, 23, 29}, are admissible: at m = 7 all seven values
-- 1471, ..., 1499 are primes above 29, which settles every prime p <= 29, and m = 0 settles every p > 29.
-- Dickson's conjecture gives infinitely many m with all seven prime. For k = 7m the block (30k, 30k + 30)
-- then holds exactly these seven primes: every other number in it is divisible by 2, 3 or 5, or is
-- 210 m + 7 = 7 (30 m + 1).

namespace OMA.A385124Proof

def S0 : Finset ℕ := {1, 11, 13, 17, 19, 23, 29}

def c : Fin 7 → ℕ := ![1, 11, 13, 17, 19, 23, 29]

theorem c_mem (i : Fin 7) : c i ∈ S0 := by
  fin_cases i <;> decide

theorem S0_eq (r : ℕ) (hr : r ∈ S0) : ∃ i : Fin 7, c i = r := by
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

theorem c_le (i : Fin 7) : 1 ≤ c i ∧ c i ≤ 29 := by
  fin_cases i <;> simp [c]

theorem admissible (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, ∀ i, ¬ p ∣ c i + 210 * n := by
  by_cases hp29 : p ≤ 29
  · refine ⟨7, fun i hdvd => ?_⟩
    have hprime : (c i + 210 * 7).Prime := by
      fin_cases i <;> norm_num [c]
    have hbig : 29 < c i + 210 * 7 := by have := (c_le i).1; omega
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
    · exact hp.ne_one h
    · omega
  · refine ⟨0, fun i hdvd => ?_⟩
    have h1 := c_le i
    have : p ≤ c i := Nat.le_of_dvd (by omega) (by simpa using hdvd)
    omega

theorem block (m : ℕ) (hm : 1 ≤ m) (h : ∀ i : Fin 7, (c i + 210 * m).Prime) :
    ((Finset.Ioo (30 * (7 * m)) (30 * (7 * m) + 30)).filter Nat.Prime).card = 7 := by
  have e : (Finset.Ioo (30 * (7 * m)) (30 * (7 * m) + 30)).filter Nat.Prime =
      S0.image (fun r => 210 * m + r) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      obtain ⟨r, rfl⟩ : ∃ r, x = 210 * m + r := ⟨x - 210 * m, by omega⟩
      have hr : r < 30 := by omega
      have hr0 : 0 < r := by omega
      interval_cases r <;> first
        | exact ⟨_, by decide, rfl⟩
        | exact absurd hx (Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by norm_num) (by omega))
        | exact absurd hx (Nat.not_prime_of_dvd_of_lt (m := 3) (by omega) (by norm_num) (by omega))
        | exact absurd hx (Nat.not_prime_of_dvd_of_lt (m := 5) (by omega) (by norm_num) (by omega))
        | exact absurd hx (Nat.not_prime_of_dvd_of_lt (m := 7) (by omega) (by norm_num) (by omega))
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, rfl⟩ := S0_eq r hr
      have hb := c_le i
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [add_comm]
      exact h i
  rw [e, Finset.card_image_of_injective _ (add_right_injective (210 * m))]
  rfl

end OMA.A385124Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a385124.main := by
  intro hD
  have hinf := hD 7 OMA.A385124Proof.c (fun _ => 210) (fun _ => by norm_num)
    (fun p hp => OMA.A385124Proof.admissible p hp)
  have himg := hinf.image (f := fun m => 7 * m) (fun a _ b _ hab => by simpa using hab)
  apply himg.mono
  rintro k ⟨m, hm, rfl⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      subst h0
      have h0' : Nat.Prime 1 := by simpa [OMA.A385124Proof.c] using hm 0
      exact Nat.not_prime_one h0'
    · exact h0
  exact OMA.A385124Proof.block m hm1 hm
