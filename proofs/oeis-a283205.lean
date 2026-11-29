import OMAStatements.S_oeis_a283205

-- Problem: A283205, every natural number is a sum of two terms (under Part II of Sun's conjecture).
-- Credit: @ReSparkOS
-- Part II writes n = x^2 + y^2 + z^2 + w^2 with x + 3y and z + 3w squares; then a = x^2 + y^2 and
-- b = z^2 + w^2 are both terms, and n = a + b.

theorem OMA.solution : type_of% @OMA.S_oeis_a283205.main := by
  intro h n
  obtain ⟨x, y, z, w, -, hn, hxy, hzw⟩ := h n
  exact ⟨x ^ 2 + y ^ 2, z ^ 2 + w ^ 2, ⟨x, y, rfl, hxy⟩, ⟨z, w, rfl, hzw⟩, by rw [hn]; ring⟩
