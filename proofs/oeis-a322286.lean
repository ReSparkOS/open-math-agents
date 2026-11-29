import OMAStatements.S_oeis_a322286

-- Problem: A322286, under Erdos's conjecture on arithmetic progressions every value r occurs on a set of indices
-- with convergent sum of reciprocals.
-- Credit: @ReSparkOS
-- The greedy rule never completes a 4-term progression of positions m, m + d, m + 2d, m + 3d (m >= 1, d >= 1)
-- whose values are in arithmetic progression, in particular never a constant one (difference 0). So the level set
-- {n | a n = r} has no 4-term progression with first term >= 1, hence no 5-term progression at all; by the
-- conjecture (contrapositive) its sum of reciprocals converges. The greedy value exists because only finitely many
-- values (at most 4 max_{j<k} a j) are excluded.

namespace OMA.A322286Proof

open OMA.S_oeis_a322286

theorem a_mem (k : ℕ) : 1 ≤ a k ∧ ∀ s : ℕ, ∀ _h : 1 ≤ s ∧ 3 * s < k, ¬ ∃ d : ℕ,
      a (k - 2 * s) = a (k - 3 * s) + d ∧ a (k - s) = a (k - 3 * s) + 2 * d ∧
      a k = a (k - 3 * s) + 3 * d := by
  have hne : {v : ℕ | 1 ≤ v ∧ ∀ s : ℕ, ∀ _h : 1 ≤ s ∧ 3 * s < k, ¬ ∃ d : ℕ,
      a (k - 2 * s) = a (k - 3 * s) + d ∧ a (k - s) = a (k - 3 * s) + 2 * d ∧
      v = a (k - 3 * s) + 3 * d}.Nonempty := by
    refine ⟨4 * (Finset.range k).sup a + 1, by omega, fun s hs => ?_⟩
    rintro ⟨d, h1, -, h3⟩
    have b1 : a (k - 3 * s) ≤ (Finset.range k).sup a :=
      Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    have b2 : a (k - 2 * s) ≤ (Finset.range k).sup a :=
      Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    omega
  have h := Nat.sInf_mem hne
  rw [← a] at h
  exact h

theorem no_constant_ap (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h1 : a (m + d) = a m) (h2 : a (m + 2 * d) = a m) (h3 : a (m + 3 * d) = a m) : False := by
  have hk := (a_mem (m + 3 * d)).2 d ⟨hd, by omega⟩
  apply hk
  refine ⟨0, ?_, ?_, ?_⟩
  · have e1 : m + 3 * d - 2 * d = m + d := by omega
    have e2 : m + 3 * d - 3 * d = m := by omega
    rw [e1, e2, h1]; ring
  · have e1 : m + 3 * d - d = m + 2 * d := by omega
    have e2 : m + 3 * d - 3 * d = m := by omega
    rw [e1, e2, h2]; ring
  · have e2 : m + 3 * d - 3 * d = m := by omega
    rw [e2, h3]; ring

end OMA.A322286Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a322286.main := by
  intro hE r hr
  have hf : (fun n : ℕ => if OMA.S_oeis_a322286.a n = r then (1 : ℝ) / n else 0) =
      ({n : ℕ | OMA.S_oeis_a322286.a n = r}).indicator (fun n : ℕ => (1 : ℝ) / n) := by
    funext n
    simp [Set.indicator]
  rw [hf]
  by_contra hns
  obtain ⟨m, d, hd, hmem⟩ := hE _ hns 5
  have v : ∀ i < 5, OMA.S_oeis_a322286.a (m + i * d) = r := fun i hi => hmem i hi
  have v1 := v 1 (by norm_num)
  have v2 := v 2 (by norm_num)
  have v3 := v 3 (by norm_num)
  have v4 := v 4 (by norm_num)
  apply OMA.A322286Proof.no_constant_ap (m + d) d (by omega) hd
  · have e : m + d + d = m + 2 * d := by ring
    rw [e]; rw [show 2 * d = 2 * d from rfl] at v2 ⊢
    simp only [one_mul] at v1
    rw [v2, v1]
  · have e : m + d + 2 * d = m + 3 * d := by ring
    rw [e]; simp only [one_mul] at v1; rw [v3, v1]
  · have e : m + d + 3 * d = m + 4 * d := by ring
    rw [e]; simp only [one_mul] at v1; rw [v4, v1]
