import OMAStatements.S_oeis_a358002

-- Problem: A358002, k with k - sopfr(k) and k + sopfr(k) a prime and a prime square: the family k = 27 r.
-- Credit: @ReSparkOS
-- With q = 26a + 11 we get r = (q^2 + 9)/26 = 26a^2 + 22a + 5 exactly, and sopfr is additive, so
-- sopfr(27 r) = 9 + r, 27r - (9 + r) = 26r - 9 = q^2 (a prime square) and 27r + (9 + r) = 28r + 9 (prime).
-- For infinitely many q: 26X + 11, 26X^2 + 22X + 5 and 728X^2 + 616X + 149 are primitive and irreducible over Z
-- (negative discriminants), the products of their values at 0 and 1 are 8195 and 2927773, coprime, so no prime
-- divides every product; Schinzel's hypothesis applies with q = 26t + 11.

namespace OMA.A358002Proof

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

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = n) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

theorem sopfr_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_oeis_a358002.sopfr (a * b) = OMA.S_oeis_a358002.sopfr a + OMA.S_oeis_a358002.sopfr b := by
  unfold OMA.S_oeis_a358002.sopfr
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index' (by simp) (by intros; ring)]

theorem sopfr_prime (p : ℕ) (hp : p.Prime) : OMA.S_oeis_a358002.sopfr p = p := by
  unfold OMA.S_oeis_a358002.sopfr
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  ring

theorem sopfr_27 : OMA.S_oeis_a358002.sopfr 27 = 9 := by
  have e : (27 : ℕ) = 3 * 3 * 3 := by norm_num
  rw [e, sopfr_mul _ _ (by norm_num) (by norm_num), sopfr_mul _ _ (by norm_num) (by norm_num),
    sopfr_prime 3 (by norm_num)]

end OMA.A358002Proof

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a358002.main := by
  refine ⟨fun q ⟨hq, hmod, hr, hr2⟩ => ?_, fun hH => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, q = 26 * a + 11 := ⟨q / 26, by omega⟩
    have hr_eq : ((26 * a + 11) ^ 2 + 9) / 26 = 26 * a ^ 2 + 22 * a + 5 := by
      have : (26 * a + 11) ^ 2 + 9 = 26 * (26 * a ^ 2 + 22 * a + 5) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hr_eq] at hr hr2 ⊢
    have hs : OMA.S_oeis_a358002.sopfr (27 * (26 * a ^ 2 + 22 * a + 5)) = 9 + (26 * a ^ 2 + 22 * a + 5) := by
      rw [OMA.A358002Proof.sopfr_mul 27 _ (by norm_num) hr.ne_zero, OMA.A358002Proof.sopfr_27,
        OMA.A358002Proof.sopfr_prime _ hr]
    right
    rw [hs]
    refine ⟨?_, ?_⟩
    · have e : 27 * (26 * a ^ 2 + 22 * a + 5) + (9 + (26 * a ^ 2 + 22 * a + 5)) =
          28 * (26 * a ^ 2 + 22 * a + 5) + 9 := by ring
      rw [e]; exact hr2
    · refine ⟨26 * a + 11, hq, ?_⟩
      have e : 27 * (26 * a ^ 2 + 22 * a + 5) = (26 * a + 11) ^ 2 + (9 + (26 * a ^ 2 + 22 * a + 5)) := by ring
      omega
  · have hl : Irreducible (C (26 : ℤ) * X + C 11) :=
      OMA.A358002Proof.lin_irred 26 11 (by norm_num)
        (OMA.A358002Proof.prim_of _ 1 0 26 11 3 (-7) (by simp [coeff_X, coeff_C]) (by simp [coeff_X, coeff_C]) (by norm_num))
    have hq1 : Irreducible (C (26 : ℤ) * X ^ 2 + C 22 * X + C 5) :=
      OMA.A358002Proof.quad_irred 26 22 5 (by norm_num)
        (OMA.A358002Proof.prim_of _ 2 0 26 5 1 (-5) (by simp [coeff_X, coeff_C, coeff_X_pow])
          (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
        (OMA.A358002Proof.not_sq_neg _ (by norm_num))
    have hq2 : Irreducible (C (728 : ℤ) * X ^ 2 + C 616 * X + C 149) :=
      OMA.A358002Proof.quad_irred 728 616 149 (by norm_num)
        (OMA.A358002Proof.prim_of _ 2 0 728 149 35 (-171) (by simp [coeff_X, coeff_C, coeff_X_pow])
          (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
        (OMA.A358002Proof.not_sq_neg _ (by norm_num))
    have inf := hH 3 ![C (26 : ℤ) * X + C 11, C (26 : ℤ) * X ^ 2 + C 22 * X + C 5,
        C (728 : ℤ) * X ^ 2 + C 616 * X + C 149]
      (by
        intro i
        fin_cases i
        · exact ⟨hl, by show 0 < (C (26 : ℤ) * X + C 11).leadingCoeff; rw [leadingCoeff_linear (by norm_num)]; norm_num⟩
        · exact ⟨hq1, by show 0 < (C (26 : ℤ) * X ^ 2 + C 22 * X + C 5).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩
        · exact ⟨hq2, by show 0 < (C (728 : ℤ) * X ^ 2 + C 616 * X + C 149).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩)
      (fun l hl => by
        by_cases h0 : (l : ℤ) ∣ 8195
        · refine ⟨1, ?_⟩
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X]
          norm_num
          intro hb
          have a1 : l ∣ 8195 := by exact_mod_cast h0
          have a2 : l ∣ 2927773 := by exact_mod_cast hb
          have hg := Nat.dvd_gcd a1 a2
          norm_num at hg
          exact hl.ne_one hg
        · refine ⟨0, ?_⟩
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X]
          norm_num
          exact h0)
    have himg := inf.image (f := fun t : ℕ => 26 * t + 11) (fun a _ b _ hab => by simp only at hab; omega)
    refine himg.mono ?_
    rintro q ⟨t, ht, rfl⟩
    have h0 := (ht 0).2
    have h1 := (ht 1).2
    have h2 := (ht 2).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0 h1 h2
    rw [OMA.A358002Proof.natAbs_eq _ (26 * t + 11) (by push_cast; ring)] at h0
    rw [OMA.A358002Proof.natAbs_eq _ (26 * t ^ 2 + 22 * t + 5) (by push_cast; ring)] at h1
    rw [OMA.A358002Proof.natAbs_eq _ (728 * t ^ 2 + 616 * t + 149) (by push_cast; ring)] at h2
    have hr_eq : ((26 * t + 11) ^ 2 + 9) / 26 = 26 * t ^ 2 + 22 * t + 5 := by
      have : (26 * t + 11) ^ 2 + 9 = 26 * (26 * t ^ 2 + 22 * t + 5) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    show OMA.S_oeis_a358002.Special (26 * t + 11)
    refine ⟨h0, by omega, ?_, ?_⟩
    · rw [hr_eq]; exact h1
    · rw [hr_eq]
      have e : 28 * (26 * t ^ 2 + 22 * t + 5) + 9 = 728 * t ^ 2 + 616 * t + 149 := by ring
      rw [e]; exact h2
