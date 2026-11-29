import OMAStatements.S_oeis_a046363

-- Problem: A046363 contains infinitely many products of three primes (under the ternary Goldbach statement).
-- Credit: @ReSparkOS
-- For every prime s > 5 write s = p + q + r with p, q, r prime. Then m = p q r is composite, has exactly three
-- prime factors counted with multiplicity, and the sum of its prime factors is s, a prime. Since s is recovered
-- from m, infinitely many primes s give infinitely many such m.

theorem OMA.solution : type_of% @OMA.S_oeis_a046363.main := by
  intro hT
  have hcover : {s : ℕ | s.Prime ∧ 5 < s} ⊆ (fun m => m.primeFactorsList.sum) ''
      {m : ℕ | OMA.S_oeis_a046363.IsTerm m ∧ OMA.S_oeis_a046363.IsTriprime m} := by
    rintro s ⟨hs, hs5⟩
    obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hT s (hs.odd_of_ne_two (by omega)) hs5
    have hperm : (p * q * r).primeFactorsList.Perm [p, q, r] := by
      have h1 := Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
      have h2 := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
      rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h2
      rw [Nat.primeFactorsList_prime hr] at h1
      exact h1.trans (h2.append_right [r])
    have hs' : (p * q * r).primeFactorsList.sum = s := by
      rw [hperm.sum_eq, hsum]
      simp only [List.sum_cons, List.sum_nil]
      ring
    refine ⟨p * q * r, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hs'⟩
    · have h4 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      have h8 : 2 * 2 * 2 ≤ p * q * r := Nat.mul_le_mul h4 hr.two_le
      omega
    · have h4 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      exact Nat.not_prime_mul (by omega) hr.ne_one
    · rw [hs']
      exact hs
    · unfold OMA.S_oeis_a046363.IsTriprime
      rw [hperm.length_eq]
      rfl
  have hprimes : {s : ℕ | s.Prime ∧ 5 < s}.Infinite := by
    have := Nat.infinite_setOf_prime.diff (Set.finite_le_nat 5)
    refine this.mono (fun s hs => ⟨hs.1, ?_⟩)
    have h2 : ¬ s ≤ 5 := hs.2
    omega
  exact ((hprimes.mono hcover).of_image _)
