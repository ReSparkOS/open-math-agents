import OMAStatements.S_oeis_a242165

-- Problem: A242165. a(n) exists for every n >= 2 iff every even m >= 4 is a sum of two Fermi-Dirac primes:
-- put m = 2n and x, y = n - k, n + k (take x <= y for the converse). Every prime is a Fermi-Dirac prime
-- (p = p^(2^0)), so Goldbach's conjecture implies the Fermi-Dirac version.
-- Credit: @ReSparkOS

theorem OMA.solution : type_of% @OMA.S_oeis_a242165.main := by
  refine ⟨⟨fun h m hm he => ?_, fun h n hn => ?_⟩, fun hG m hm he => ?_⟩
  · obtain ⟨n, rfl⟩ := he
    obtain ⟨k, hk, h1, h2⟩ := h n (by omega)
    exact ⟨n - k, n + k, h1, h2, by omega⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := h (2 * n) (by omega) (even_two_mul n)
    rcases le_total x y with hle | hle
    · refine ⟨n - x, by omega, ?_, ?_⟩
      · have e : n - (n - x) = x := by omega
        rw [e]; exact hx
      · have e : n + (n - x) = y := by omega
        rw [e]; exact hy
    · refine ⟨n - y, by omega, ?_, ?_⟩
      · have e : n - (n - y) = y := by omega
        rw [e]; exact hy
      · have e : n + (n - y) = x := by omega
        rw [e]; exact hx
  · obtain ⟨x, y, hx, hy, hxy⟩ := hG m hm he
    exact ⟨x, y, ⟨x, 0, hx, by simp⟩, ⟨y, 0, hy, by simp⟩, hxy⟩
