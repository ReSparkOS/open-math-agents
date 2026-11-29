import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @ReSparkOS
-- The class a = 424 mod 848 is empty, so A = 0 works.
-- a is an odd multiple of 424, so 2^424 + 1 divides 2^a + 1, and 2^424 + 1 = 257 * 1697 * C
-- (written (2^212)^2 + 1 below so that norm_num evaluates the power).
-- Forced simple primes: 257 -> 43 -> 11 and 1697 -> 283 -> 71 (from 2^424 + 1), 547 -> 137 -> 23 (from 3^7 + 1).
-- The successors of 257, 11, 1697, 71, 137, 23 supply 1 + 1 + 1 + 2 + 1 + 1 = 7 factors 3.
-- C is odd and 2 mod 3, so it has a prime factor r = 2 mod 3 (no primality of C is needed); r is a simple
-- prime of n, it is none of the six primes above (none of them divides C), and r + 1 supplies an eighth
-- factor 3, while the balance equation allows only seven.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main

namespace OMA.Helpers

/-- A natural number that is `2` modulo `3` has a prime factor that is `2` modulo `3`. -/
lemma e1052_exists_prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn1 : n ≠ 1 := by omega
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨n.minFac, hp, h2, Nat.minFac_dvd n⟩
    · obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hmul : (n.minFac % 3) * (k % 3) % 3 = 2 := by
        rw [← Nat.mul_mod, ← hk]
        exact hn
      have hx : n.minFac % 3 = 0 ∨ n.minFac % 3 = 1 := by omega
      rcases hx with hx | hx
      · rw [hx] at hmul
        simp at hmul
      · rw [hx, one_mul] at hmul
        have hk3 : k % 3 = 2 := by omega
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0] at hk3
            simp at hk3
          · exact h0
        have hklt : k < n := by
          have h2le := hp.two_le
          calc k < n.minFac * k := by nlinarith
            _ = n := hk.symm
        obtain ⟨r, hr, hr3, hrk⟩ := ih k hklt hk3
        exact ⟨r, hr, hr3, hrk.trans (Dvd.intro_left n.minFac hk.symm)⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ h424 _ => ?_⟩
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
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, -, -, -, -, S7, -⟩ := facts hP hK E
  have h424' : n.factorization 2 % (2 * 424) = 424 := by
    rw [ha]
    exact h424
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 424) h424'
  rw [show (2 : ℕ) ^ 424 = (2 ^ 212) ^ 2 by rw [← pow_mul]] at hd
  have hfac : ((2 : ℕ) ^ 212) ^ 2 + 1 = 257 * 1697 *
      99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
    norm_num
  have R : ∀ x : ℕ, x ∣ (2 ^ 212) ^ 2 + 1 → x ∣ 2 ^ n.factorization 2 + 1 := fun x hx => hx.trans hd
  -- the forced simple primes
  have g257 := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g1697 := S2 1697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1697 (by norm_num))
  have g43 := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g11 := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
  have g283 := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 1697 g1697 (by norm_num)
  have g71 := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
  have g547 := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have g23 := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
  -- a prime factor of the cofactor that is 2 mod 3
  obtain ⟨r, hr, hr3, hrC⟩ := OMA.Helpers.e1052_exists_prime_two_mod_three
    99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
    (by norm_num)
  have hr2 : r ≠ 2 := by
    rintro rfl
    revert hrC
    norm_num
  have hr3' : r ≠ 3 := by
    rintro rfl
    norm_num at hr3
  have gr := S2 r hr hr2 (hnz hr3') (R r (by rw [hfac]; exact Dvd.dvd.mul_left hrC _))
  have hrS : r ∉ insert 23 (insert 137 (insert 71 (insert 1697 (insert 11
      (insert 257 (∅ : Finset ℕ)))))) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hrC <;> norm_num
  have hr1 : 3 ^ 1 ∣ r + 1 := by
    rw [pow_one]
    omega
  -- count the factors 3
  have b0 : (∅ : Finset ℕ) ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ∧
      3 ^ 0 ∣ (2 ^ n.factorization 2 + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [pow_zero]; exact one_dvd _⟩
  have b1 := bud_cons b0 g257 (by simp) (by norm_num : 3 ^ 1 ∣ 257 + 1)
  have b2 := bud_cons b1 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
  have b3 := bud_cons b2 g1697 (by simp) (by norm_num : 3 ^ 1 ∣ 1697 + 1)
  have b4 := bud_cons b3 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
  have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
  have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
  have b7 := bud_cons b6 gr hrS hr1
  exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
