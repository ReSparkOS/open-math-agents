import OMAStatements.S_oeis_a275148

-- Problem: A275148, record positions of A085099 (least k >= 1 with n + k^2 prime), under Bunyakovsky's conjecture.
-- Credit: @ReSparkOS
-- Part 1: X^2 + n (n >= 1) is monic of degree 2 with no integer root, hence irreducible over Z
-- (Monic.irreducible_iff_roots_eq_zero_of_degree_le_three); its values at 0 and 1 are n and n + 1, so no prime
-- divides every value; Bunyakovsky gives x > 0 with x^2 + n prime.
-- Part 2: A085099 is unbounded: for N = (K!)^2 (K!^2 + 2), N + 1 = (K!^2 + 1)^2 and, for 2 <= k <= K, k^2 divides
-- N + k^2, so no k <= K works. An unbounded sequence has infinitely many record positions: the least m >= 1 whose
-- value exceeds every value on [1, B] is a record beyond B.

namespace OMA.A275148Proof

open Polynomial

theorem monic_q (n : ℕ) : (X ^ 2 + C (n : ℤ) : ℤ[X]).Monic := monic_X_pow_add_C _ (by norm_num)

theorem irred (n : ℕ) (hn : 1 ≤ n) : Irreducible (X ^ 2 + C (n : ℤ) : ℤ[X]) := by
  have hm := monic_q n
  have hdeg : (X ^ 2 + C (n : ℤ) : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at ha
  have h1 : (0 : ℤ) ≤ a ^ 2 := sq_nonneg a
  have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  linarith

theorem part1 (hB : OMA.S_oeis_a275148.Bunyakovsky) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime := by
  have hinf := hB (X ^ 2 + C (n : ℤ)) (irred n hn) (by rw [(monic_q n).leadingCoeff]; norm_num)
    (fun p hp => by
      by_cases hpn : (p : ℤ) ∣ n
      · refine ⟨1, fun hd => ?_⟩
        simp only [eval_add, eval_pow, eval_X, eval_C, one_pow] at hd
        have h1 : (p : ℤ) ∣ 1 := by
          have := dvd_sub hd hpn
          simpa using this
        have h2 : p ∣ 1 := by exact_mod_cast h1
        exact hp.ne_one (Nat.dvd_one.mp h2)
      · exact ⟨0, by simpa using hpn⟩)
  obtain ⟨x, hx, hx0⟩ := hinf.exists_gt 0
  refine ⟨x, hx0, ?_⟩
  simp only [Set.mem_setOf_eq, eval_add, eval_pow, eval_X, eval_C] at hx
  have h := Int.prime_iff_natAbs_prime.mp hx
  have e : ((x : ℤ) ^ 2 + (n : ℤ)) = ((n + x ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rwa [e, Int.natAbs_natCast] at h

theorem spec (hB : OMA.S_oeis_a275148.Bunyakovsky) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ OMA.S_oeis_a275148.A085099 n ∧ (n + (OMA.S_oeis_a275148.A085099 n) ^ 2).Prime := by
  obtain ⟨k, hk1, hkp⟩ := part1 hB n hn
  have hne : {k : ℕ | 1 ≤ k ∧ (n + k ^ 2).Prime}.Nonempty := ⟨k, hk1, hkp⟩
  exact Nat.sInf_mem hne

theorem unbounded (hB : OMA.S_oeis_a275148.Bunyakovsky) (K : ℕ) :
    ∃ n, 1 ≤ n ∧ K < OMA.S_oeis_a275148.A085099 n := by
  have hF1 : 1 ≤ (Nat.factorial K) ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos K)
  refine ⟨(Nat.factorial K) ^ 2 * ((Nat.factorial K) ^ 2 + 2), by nlinarith, ?_⟩
  obtain ⟨h1, hp⟩ := spec hB ((Nat.factorial K) ^ 2 * ((Nat.factorial K) ^ 2 + 2)) (by nlinarith)
  by_contra hle
  push_neg at hle
  generalize hk : OMA.S_oeis_a275148.A085099 ((Nat.factorial K) ^ 2 * ((Nat.factorial K) ^ 2 + 2)) = k at h1 hp hle
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    rw [hk1] at hp
    have e : (Nat.factorial K) ^ 2 * ((Nat.factorial K) ^ 2 + 2) + 1 ^ 2 =
        ((Nat.factorial K) ^ 2 + 1) * ((Nat.factorial K) ^ 2 + 1) := by ring
    rw [e] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · have hkd : k ∣ Nat.factorial K := Nat.dvd_factorial (by omega) hle
    have hk2' : k ^ 2 ∣ (Nat.factorial K) ^ 2 := pow_dvd_pow_of_dvd hkd 2
    have hdvd : k ^ 2 ∣ (Nat.factorial K) ^ 2 * ((Nat.factorial K) ^ 2 + 2) + k ^ 2 :=
      dvd_add (Dvd.dvd.mul_right hk2' _) (dvd_refl _)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by nlinarith) (by nlinarith) hp

theorem records_infinite (hB : OMA.S_oeis_a275148.Bunyakovsky) :
    Set.Infinite {m : ℕ | OMA.S_oeis_a275148.IsRecord m} := by
  classical
  apply Set.infinite_of_not_bddAbove
  rintro ⟨Bd, hBd⟩
  obtain ⟨n0, hn01, hn0⟩ := unbounded hB ((Finset.Icc 1 Bd).sup OMA.S_oeis_a275148.A085099)
  have hex : ∃ m, 1 ≤ m ∧ (Finset.Icc 1 Bd).sup OMA.S_oeis_a275148.A085099 < OMA.S_oeis_a275148.A085099 m :=
    ⟨n0, hn01, hn0⟩
  have hm := Nat.find_spec hex
  have hrec : OMA.S_oeis_a275148.IsRecord (Nat.find hex) := by
    refine ⟨hm.1, fun j hj1 hjm => ?_⟩
    have hmin := Nat.find_min hex hjm
    push_neg at hmin
    exact lt_of_le_of_lt (hmin hj1) hm.2
  have hmB : Nat.find hex ≤ Bd := hBd hrec
  have hle : OMA.S_oeis_a275148.A085099 (Nat.find hex) ≤ (Finset.Icc 1 Bd).sup OMA.S_oeis_a275148.A085099 :=
    Finset.le_sup (f := OMA.S_oeis_a275148.A085099) (Finset.mem_Icc.mpr ⟨hm.1, hmB⟩)
  omega

end OMA.A275148Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := by
  intro hB
  exact ⟨fun n hn => OMA.A275148Proof.part1 hB n hn, OMA.A275148Proof.records_infinite hB⟩
