import OMAStatements.S_oeis_a284928

-- Problem: A284928. For k = 0, 1 there is no pair of primes with sum 2k (primes are at least 2, so their sum is
-- at least 4), so the term condition holds vacuously; and Goldbach's conjecture applied to 2k >= 4 gives a pair.
-- Credit: @ReSparkOS

theorem OMA.solution : type_of% @OMA.S_oeis_a284928.main := by
  refine ⟨fun k hk => ?_, fun hG k hk => ?_⟩
  · have hno : ¬ ∃ p q, OMA.S_oeis_a284928.PairAt k p q := by
      rintro ⟨p, q, hp, hq, hpq⟩
      have := hp.two_le
      have := hq.two_le
      omega
    exact ⟨hno, fun p q hpq => absurd ⟨p, q, hpq⟩ hno⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := hG (2 * k) hk (even_two_mul k)
    exact ⟨p, q, hp, hq, hpq⟩
