import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 332, so 2^332 + 1 divides 2^a + 1.
-- Forced simple primes of n: 67 <- 14767689550320172808742174828062347720350769 (prime factor of 2^332 + 1).
-- Contradiction: 17 divides 2 ^ 332 + 1 and also 67 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_490520489 : Nat.Prime 490520489 := by
  refine lucas_primality 490520489 (3 : ZMod 490520489) ?_ (fun q hq hd => ?_)
  · rw [show 490520489 - 1 = 490520488 from by norm_num]
    reduce_mod_char
  · have e : 490520489 - 1 = [2 ^ 3, 5233 ^ 1, 11717 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (490520489 - 1) / 2 = 245260244 from by norm_num]
      have h2 : (3 : ZMod 490520489) ^ 245260244 = ((490520488 : ℕ) : ZMod 490520489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (490520489 - 1) / 5233 = 93736 from by norm_num]
      have h2 : (3 : ZMod 490520489) ^ 93736 = ((361354964 : ℕ) : ZMod 490520489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (490520489 - 1) / 11717 = 41864 from by norm_num]
      have h2 : (3 : ZMod 490520489) ^ 41864 = ((73656678 : ℕ) : ZMod 490520489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_859638761 : Nat.Prime 859638761 := by
  refine lucas_primality 859638761 (3 : ZMod 859638761) ?_ (fun q hq hd => ?_)
  · rw [show 859638761 - 1 = 859638760 from by norm_num]
    reduce_mod_char
  · have e : 859638761 - 1 = [2 ^ 3, 5 ^ 1, 37 ^ 1, 580837 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (859638761 - 1) / 2 = 429819380 from by norm_num]
      have h2 : (3 : ZMod 859638761) ^ 429819380 = ((859638760 : ℕ) : ZMod 859638761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (859638761 - 1) / 5 = 171927752 from by norm_num]
      have h2 : (3 : ZMod 859638761) ^ 171927752 = ((343175625 : ℕ) : ZMod 859638761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (859638761 - 1) / 37 = 23233480 from by norm_num]
      have h2 : (3 : ZMod 859638761) ^ 23233480 = ((380146306 : ℕ) : ZMod 859638761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (859638761 - 1) / 580837 = 1480 from by norm_num]
      have h2 : (3 : ZMod 859638761) ^ 1480 = ((88205401 : ℕ) : ZMod 859638761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_6877110089 : Nat.Prime 6877110089 := by
  refine lucas_primality 6877110089 (3 : ZMod 6877110089) ?_ (fun q hq hd => ?_)
  · rw [show 6877110089 - 1 = 6877110088 from by norm_num]
    reduce_mod_char
  · have e : 6877110089 - 1 = [2 ^ 3, 859638761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6877110089 - 1) / 2 = 3438555044 from by norm_num]
      have h2 : (3 : ZMod 6877110089) ^ 3438555044 = ((6877110088 : ℕ) : ZMod 6877110089) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_859638761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6877110089 - 1) / 859638761 = 8 from by norm_num]
      have h2 : (3 : ZMod 6877110089) ^ 8 = ((6561 : ℕ) : ZMod 6877110089) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_715219449257 : Nat.Prime 715219449257 := by
  refine lucas_primality 715219449257 (3 : ZMod 715219449257) ?_ (fun q hq hd => ?_)
  · rw [show 715219449257 - 1 = 715219449256 from by norm_num]
    reduce_mod_char
  · have e : 715219449257 - 1 = [2 ^ 3, 13 ^ 1, 6877110089 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715219449257 - 1) / 2 = 357609724628 from by norm_num]
      have h2 : (3 : ZMod 715219449257) ^ 357609724628 = ((715219449256 : ℕ) : ZMod 715219449257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715219449257 - 1) / 13 = 55016880712 from by norm_num]
      have h2 : (3 : ZMod 715219449257) ^ 55016880712 = ((318449303460 : ℕ) : ZMod 715219449257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6877110089).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715219449257 - 1) / 6877110089 = 104 from by norm_num]
      have h2 : (3 : ZMod 715219449257) ^ 104 = ((215668167828 : ℕ) : ZMod 715219449257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_53807065687951 : Nat.Prime 53807065687951 := by
  refine lucas_primality 53807065687951 (6 : ZMod 53807065687951) ?_ (fun q hq hd => ?_)
  · rw [show 53807065687951 - 1 = 53807065687950 from by norm_num]
    reduce_mod_char
  · have e : 53807065687951 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 2, 47 ^ 1, 131 ^ 1, 257 ^ 1, 226697 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 2 = 26903532843975 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 26903532843975 = ((53807065687950 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 3 = 17935688562650 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 17935688562650 = ((39220227318065 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 5 = 10761413137590 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 10761413137590 = ((47814351867352 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 47 = 1144831184850 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 1144831184850 = ((28159756099366 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 131 = 410740959450 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 410740959450 = ((18806798058962 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 257 = 209366014350 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 209366014350 = ((43788433727072 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53807065687951 - 1) / 226697 = 237352350 from by norm_num]
      have h2 : (6 : ZMod 53807065687951) ^ 237352350 = ((23705305546796 : ℕ) : ZMod 53807065687951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  refine lucas_primality 692709477974487648734443327 (3 : ZMod 692709477974487648734443327) ?_ (fun q hq hd => ?_)
  · rw [show 692709477974487648734443327 - 1 = 692709477974487648734443326 from by norm_num]
    reduce_mod_char
  · have e : 692709477974487648734443327 - 1 = [2 ^ 1, 3 ^ 2, 715219449257 ^ 1, 53807065687951 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (692709477974487648734443327 - 1) / 2 = 346354738987243824367221663 from by norm_num]
      have h2 : (3 : ZMod 692709477974487648734443327) ^ 346354738987243824367221663 = ((692709477974487648734443326 : ℕ) : ZMod 692709477974487648734443327) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (692709477974487648734443327 - 1) / 3 = 230903159324829216244814442 from by norm_num]
      have h2 : (3 : ZMod 692709477974487648734443327) ^ 230903159324829216244814442 = ((52807423163903156381598495 : ℕ) : ZMod 692709477974487648734443327) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_715219449257).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (692709477974487648734443327 - 1) / 715219449257 = 968527182383118 from by norm_num]
      have h2 : (3 : ZMod 692709477974487648734443327) ^ 968527182383118 = ((625989279323171623087501234 : ℕ) : ZMod 692709477974487648734443327) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_53807065687951).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (692709477974487648734443327 - 1) / 53807065687951 = 12873950086626 from by norm_num]
      have h2 : (3 : ZMod 692709477974487648734443327) ^ 12873950086626 = ((419665963114926294856621814 : ℕ) : ZMod 692709477974487648734443327) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  refine lucas_primality 14767689550320172808742174828062347720350769 (7 : ZMod 14767689550320172808742174828062347720350769) ?_ (fun q hq hd => ?_)
  · rw [show 14767689550320172808742174828062347720350769 - 1 = 14767689550320172808742174828062347720350768 from by norm_num]
    reduce_mod_char
  · have e : 14767689550320172808742174828062347720350769 - 1 = [2 ^ 4, 3 ^ 1, 83 ^ 1, 10909 ^ 1, 490520489 ^ 1, 692709477974487648734443327 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 2 = 7383844775160086404371087414031173860175384 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 7383844775160086404371087414031173860175384 = ((14767689550320172808742174828062347720350768 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 3 = 4922563183440057602914058276020782573450256 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 4922563183440057602914058276020782573450256 = ((1768934646061643930878322032959939794020144 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 83 = 177923970485785214563158732868221056871696 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 177923970485785214563158732868221056871696 = ((14767689550320172808742174828062347451915313 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 10909 = 1353716156413985957351010617660862381552 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 1353716156413985957351010617660862381552 = ((13029150167943006420553523206774892107027016 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_490520489).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 490520489 = 30106162497771164068015464340904112 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 30106162497771164068015464340904112 = ((11421621838225009466141064670877524907549464 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_692709477974487648734443327).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14767689550320172808742174828062347720350769 - 1) / 692709477974487648734443327 = 21318734649771984 from by norm_num]
      have h2 : (7 : ZMod 14767689550320172808742174828062347720350769) ^ 21318734649771984 = ((8417373205933587224583684073786332324614032 : ℕ) : ZMod 14767689550320172808742174828062347720350769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `332` when `3 ^ 7` is the only repeated odd prime power. -/
theorem k_d332 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 332 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 332 = (2 ^ 200) ^ 1 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14767689550320172808742174828062347720350769 : 14767689550320172808742174828062347720350769 ∈ P :=
    S2 14767689550320172808742174828062347720350769 prime_14767689550320172808742174828062347720350769 (by norm_num) (hnz (by norm_num)) (R 14767689550320172808742174828062347720350769 (by norm_num))
  have g67 : 67 ∈ P :=
    S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 14767689550320172808742174828062347720350769 g14767689550320172808742174828062347720350769 (by norm_num)
  exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hcls _ => ?_⟩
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
  have hD : n.factorization 2 % (2 * 332) = 332 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d332 hP E (two_pow_add_one_dvd_of_odd_mul (d := 332) hD)
