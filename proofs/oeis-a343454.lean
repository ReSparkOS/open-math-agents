import OMAStatements.S_oeis_a343454

-- Problem: A343454, k with k^2 + 2 sopfr(k) and k^2 - 2 sopfr(k) both prime: the family k = 3p.
-- Credit: @ReSparkOS
-- sopfr is additive over products, so sopfr(3p) = 3 + p and (3p)^2 +- 2 sopfr(3p) = 9p^2 + 2p + 6 and
-- 9p^2 - 2p - 6, prime by assumption. For infinitely many such p: X, 9X^2 + 2X + 6 and 9X^2 - 2X - 6 are
-- primitive and irreducible over Z (discriminants -212 and 220 are not squares), the products of their values at
-- 1 and -1 are 17 and -65, coprime, so no prime divides every product; Schinzel's hypothesis applies.

namespace OMA.A343454Proof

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

theorem not_sq_neg (d : ℤ) (hd : d < 0) : ¬ IsSquare d := by
  rintro ⟨s, hs⟩
  nlinarith [mul_self_nonneg s]

theorem prim_of (f : ℤ[X]) (i j : ℕ) (a b u v : ℤ) (hi : f.coeff i = a) (hj : f.coeff j = b)
    (huv : u * a + v * b = 1) : f.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 := hr i
  have h2 := hr j
  rw [hi] at h1
  rw [hj] at h2
  exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))

theorem sopfr_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_oeis_a343454.sopfr (a * b) = OMA.S_oeis_a343454.sopfr a + OMA.S_oeis_a343454.sopfr b := by
  unfold OMA.S_oeis_a343454.sopfr
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index' (by simp) (by intros; ring)]

theorem sopfr_prime (p : ℕ) (hp : p.Prime) : OMA.S_oeis_a343454.sopfr p = p := by
  unfold OMA.S_oeis_a343454.sopfr
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  ring

theorem not_sq_220 : ¬ IsSquare ((-2 : ℤ) ^ 2 - 4 * 9 * (-6)) := by
  rintro ⟨s, hs⟩
  norm_num at hs
  rcases le_or_gt s 14 with h | h
  · rcases le_or_gt (-14) s with h' | h'
    · nlinarith
    · nlinarith
  · nlinarith

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = n) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

end OMA.A343454Proof

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a343454.main := by
  refine ⟨fun p ⟨hp, h1, h2⟩ => ?_, fun hH => ?_⟩
  · have hs : OMA.S_oeis_a343454.sopfr (3 * p) = 3 + p := by
      rw [OMA.A343454Proof.sopfr_mul 3 p (by norm_num) hp.ne_zero, OMA.A343454Proof.sopfr_prime 3 (by norm_num),
        OMA.A343454Proof.sopfr_prime p hp]
    refine ⟨?_, ?_⟩
    · rw [hs]
      have e : (3 * p) ^ 2 + 2 * (3 + p) = 9 * p ^ 2 + 2 * p + 6 := by ring
      rw [e]; exact h1
    · rw [hs]
      have e : (3 * p) ^ 2 - 2 * (3 + p) = 9 * p ^ 2 - 2 * p - 6 := by
        have : (3 * p) ^ 2 = 9 * p ^ 2 := by ring
        rw [this]; omega
      rw [e]; exact h2
  · have hq1 : Irreducible (C (9 : ℤ) * X ^ 2 + C 2 * X + C 6) :=
      OMA.A343454Proof.quad_irred 9 2 6 (by norm_num)
        (OMA.A343454Proof.prim_of _ 2 1 9 2 1 (-4) (by simp [coeff_X, coeff_C, coeff_X_pow])
          (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
        (OMA.A343454Proof.not_sq_neg _ (by norm_num))
    have hq2 : Irreducible (C (9 : ℤ) * X ^ 2 + C (-2) * X + C (-6)) :=
      OMA.A343454Proof.quad_irred 9 (-2) (-6) (by norm_num)
        (OMA.A343454Proof.prim_of _ 2 1 9 (-2) 1 4 (by simp [coeff_X, coeff_C, coeff_X_pow])
          (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
        OMA.A343454Proof.not_sq_220
    have inf := hH 3 ![X, C (9 : ℤ) * X ^ 2 + C 2 * X + C 6, C (9 : ℤ) * X ^ 2 + C (-2) * X + C (-6)]
      (by
        intro i
        fin_cases i
        · exact ⟨irreducible_X, by show 0 < (X : ℤ[X]).leadingCoeff; simp⟩
        · exact ⟨hq1, by show 0 < (C (9 : ℤ) * X ^ 2 + C 2 * X + C 6).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩
        · exact ⟨hq2, by show 0 < (C (9 : ℤ) * X ^ 2 + C (-2) * X + C (-6)).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩)
      (fun l hl => by
        by_cases h17 : (l : ℤ) ∣ 17
        · refine ⟨-1, ?_⟩
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X]
          norm_num
          intro hb
          have a1 : l ∣ 17 := by exact_mod_cast h17
          have a2 : l ∣ 65 := by exact_mod_cast hb
          have hg := Nat.dvd_gcd a1 a2
          norm_num at hg
          exact hl.ne_one hg
        · refine ⟨1, ?_⟩
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X]
          norm_num
          exact h17)
    have himg := inf.image (f := fun m : ℕ => 3 * m) (fun a _ b _ hab => by simp only at hab; omega)
    refine himg.mono ?_
    rintro k ⟨m, hm, rfl⟩
    have h0 := (hm 0).2
    have h1 := hm 1
    have h2 := hm 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0 h1 h2
    rw [Int.natAbs_natCast] at h0
    rw [OMA.A343454Proof.natAbs_eq _ (9 * m ^ 2 + 2 * m + 6) (by push_cast; ring)] at h1
    have hle : 2 * m + 6 ≤ 9 * m ^ 2 := by
      have : (2 * (m : ℤ) + 6) < 9 * (m : ℤ) ^ 2 := by linarith [h2.1]
      exact_mod_cast this.le
    rw [OMA.A343454Proof.natAbs_eq _ (9 * m ^ 2 - 2 * m - 6) (by
      rw [show 9 * m ^ 2 - 2 * m - 6 = 9 * m ^ 2 - (2 * m + 6) by omega, Nat.cast_sub hle]
      push_cast; ring)] at h2
    exact ⟨m, ⟨h0, h1.2, h2.2⟩, rfl⟩
