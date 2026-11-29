import OMAStatements.S_oeis_a386257

-- Problem: A386257, numbers k >= 1 such that k + A067666(k) is a square: the family 5 p q.
-- Credit: @ReSparkOS
-- Part 1: with p = 2t + 1 the relation 4q = 21p^2 - 10p - 99 reads q = 21t^2 + 16t - 22. The polynomials 2X + 1
-- and 21X^2 + 16X - 22 are primitive and irreducible over Z (discriminant 2104 is not a square), the product of
-- their values is -22 at 0 and 17 at -1, so no prime divides every value, and Schinzel's hypothesis gives
-- infinitely many t with both values prime; t -> (2t + 1, q) is injective.
-- Part 2: the sum of the squares of the prime factors (with multiplicity) is additive, so for k = 5pq it is
-- 25 + p^2 + q^2; with p = 2u + 1 and q = 21u^2 + 16u - 22 one checks 5pq + 25 + p^2 + q^2 = (q + 5u + 2)^2.

namespace OMA.A386257Proof

open Polynomial

theorem quad_irred (a b c : ℤ) (ha : a ≠ 0) (hprim : (C a * X ^ 2 + C b * X + C c : ℤ[X]).IsPrimitive)
    (hdisc : ¬ IsSquare (b ^ 2 - 4 * a * c)) : Irreducible (C a * X ^ 2 + C b * X + C c : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C a * X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by exact_mod_cast ha)]
    simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    apply hdisc
    have hs : IsSquare (((b ^ 2 - 4 * a * c : ℤ)) : ℚ) :=
      ⟨2 * a * x + b, by push_cast; linear_combination (-(4 : ℚ) * a) * hx⟩
    exact Rat.isSquare_intCast_iff.mp hs

theorem lin_irred (a b : ℤ) (ha : a ≠ 0) (hprim : (C a * X + C b : ℤ[X]).IsPrimitive) :
    Irreducible (C a * X + C b : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ) = C (a : ℚ) * X + C (b : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul]
  rw [hmap]
  apply irreducible_of_degree_eq_one
  exact degree_linear (by exact_mod_cast ha)

theorem not_sq : ¬ IsSquare ((16 : ℤ) ^ 2 - 4 * 21 * (-22)) := by
  rintro ⟨s, hs⟩
  norm_num at hs
  rcases le_or_gt s 45 with h | h
  · rcases le_or_gt (-45) s with h' | h'
    · nlinarith
    · nlinarith
  · nlinarith

theorem part1 (hH : OMA.S_oeis_a386257.GenBunyakovsky) :
    Set.Infinite {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
      4 * (pq.2 : ℤ) = 21 * (pq.1 : ℤ) ^ 2 - 10 * pq.1 - 99} := by
  have hp1 : (C (2 : ℤ) * X + C 1 : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    simp at h0
    exact isUnit_of_dvd_one h0
  have hp2 : (C (21 : ℤ) * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h2 := hr 2
    have h1 := hr 1
    norm_num [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h1 h2
    have : r ∣ 4 * 16 - 3 * 21 := dvd_sub (dvd_mul_of_dvd_right h1 4) (dvd_mul_of_dvd_right h2 3)
    exact isUnit_of_dvd_one (by norm_num at this; exact this)
  have hinf := hH 2 ![C (2 : ℤ) * X + C 1, C (21 : ℤ) * X ^ 2 + C 16 * X + C (-22)]
    (Fin.forall_fin_two.mpr
      ⟨by
        show Irreducible (C (2 : ℤ) * X + C 1) ∧ 0 < (C (2 : ℤ) * X + C 1).leadingCoeff
        exact ⟨lin_irred 2 1 (by norm_num) hp1, by rw [leadingCoeff_linear (by norm_num)]; norm_num⟩,
       by
        show Irreducible (C (21 : ℤ) * X ^ 2 + C 16 * X + C (-22)) ∧
          0 < (C (21 : ℤ) * X ^ 2 + C 16 * X + C (-22)).leadingCoeff
        exact ⟨quad_irred 21 16 (-22) (by norm_num) hp2 not_sq,
          by rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩⟩)
    (fun l hl => by
      by_cases h22 : (l : ℤ) ∣ 22
      · refine ⟨-1, ?_⟩
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        intro h17
        have a22 : l ∣ 22 := by exact_mod_cast h22
        have a17 : l ∣ 17 := by exact_mod_cast h17
        have hg := Nat.dvd_gcd a22 a17
        norm_num at hg
        exact hl.ne_one hg
      · refine ⟨0, ?_⟩
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        exact h22)
  have himg := hinf.image (f := fun t : ℕ => (2 * t + 1, ((21 : ℤ) * t ^ 2 + 16 * t + -22).natAbs))
    (fun a _ b _ hab => by
      have := congrArg Prod.fst hab
      simp only at this
      omega)
  apply himg.mono
  rintro pq ⟨t, ht, rfl⟩
  have h0 := ht 0
  have h1 := ht 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eval_add, eval_mul, eval_C,
    eval_pow, eval_X] at h0 h1
  have e0 : ((2 : ℤ) * t + 1).natAbs = 2 * t + 1 := by
    have : ((2 : ℤ) * t + 1) = ((2 * t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  simp only
  refine ⟨by rw [← e0]; exact h0.2, h1.2, ?_⟩
  have hq : (((21 : ℤ) * t ^ 2 + 16 * t + -22).natAbs : ℤ) = (21 : ℤ) * t ^ 2 + 16 * t + -22 :=
    Int.natAbs_of_nonneg (by linarith [h1.1])
  rw [hq]
  push_cast
  ring

theorem sumSq_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    OMA.S_oeis_a386257.sumSqPrimeFactors (5 * p * q) = 1 * 5 ^ 2 + 1 * p ^ 2 + 1 * q ^ 2 := by
  have h5 : Nat.Prime 5 := by norm_num
  have e : OMA.S_oeis_a386257.sumSqPrimeFactors (5 * p * q) =
      (5 * p * q).factorization.sum (fun r e => e * r ^ 2) := by
    unfold OMA.S_oeis_a386257.sumSqPrimeFactors
    rw [Finsupp.sum, Nat.support_factorization]
  rw [e, Nat.factorization_mul (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hq.ne_zero, Nat.factorization_mul (by norm_num) hp.ne_zero,
    h5.factorization, hp.factorization, hq.factorization]
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_add_index' (by simp) (by intros; ring)]
  simp

end OMA.A386257Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main := by
  refine ⟨OMA.A386257Proof.part1, fun p q hp hq hrel => ?_⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (0 : ℤ) ≤ q := by positivity
    norm_num at hrel
    linarith
  obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · obtain ⟨u, hu⟩ := h; exact ⟨u, hu⟩
  have hq' : (q : ℤ) = 21 * (u : ℤ) ^ 2 + 16 * u - 22 := by
    have h4 : 4 * (q : ℤ) = 4 * (21 * (u : ℤ) ^ 2 + 16 * u - 22) := by rw [hrel]; push_cast; ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hq.ne_zero), q + 5 * u + 2, ?_⟩
  rw [OMA.A386257Proof.sumSq_eq _ _ hp hq]
  have : ((5 * (2 * u + 1) * q + (1 * 5 ^ 2 + 1 * (2 * u + 1) ^ 2 + 1 * q ^ 2) : ℕ) : ℤ) =
      (((q + 5 * u + 2) * (q + 5 * u + 2) : ℕ) : ℤ) := by
    push_cast
    rw [hq']
    ring
  exact_mod_cast this
