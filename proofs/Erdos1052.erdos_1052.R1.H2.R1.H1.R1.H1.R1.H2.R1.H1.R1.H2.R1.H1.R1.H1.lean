import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works.
-- a = 2 mod 4 and 269 | a give a = 538 mod 1076, so 2^538 + 1 divides 2^a + 1.
-- Both 5 and 3229 divide 2^538 + 1 (3229 = 6 * 538 + 1 is a prime factor of Phi_1076(2)).
-- Hence 3229 is a simple prime of n, and 5 divides 3229 + 1 = 2 * 5 * 17 * 19.
-- But a prime dividing 2^a + 1 cannot divide p + 1 for a simple prime p: every odd prime other
-- than 3 occurs exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `a` is not an odd multiple of `538` when `3 ^ 11` is the only repeated odd prime power. -/
theorem k_d538 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 538 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 538 = (2 ^ 200) ^ 2 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3229 : 3229 ∈ P :=
    S2 3229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3229 (by norm_num))
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 3229 g3229
    (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he h4 _ _ h269 _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have h538 : n.factorization 2 % (2 * 538) = 538 := by
    rw [ha]
    obtain ⟨t, ht⟩ := h269
    omega
  exact OMA.Helpers.k_d538 hP E (two_pow_add_one_dvd_of_odd_mul (d := 538) h538)
