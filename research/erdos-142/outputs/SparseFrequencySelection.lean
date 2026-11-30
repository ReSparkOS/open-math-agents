import Mathlib.Tactic

/-! Two finite averaging steps for weighted Fourier contributions.
The generators and frequency labels are arbitrary types. -/
namespace SparseFrequencySelection

open scoped BigOperators

/-- Dropping bad outcomes costs at most their probability times a common bound.
The two finsets can in particular be the two parts of a probability space. -/
theorem good_correlation {ι : Type*} (good bad : Finset ι) (mass corr : ι → ℝ)
    {T ε M : ℝ} (hne : good.Nonempty) (hprob : ∀ i, 0 ≤ mass i)
    (hgood : ∀ i ∈ good, 0 ≤ corr i) (hbad : ∀ i ∈ bad, corr i ≤ M)
    (hnorm : (∑ i ∈ good, mass i) + (∑ i ∈ bad, mass i) = 1)
    (hmean : T ≤ (∑ i ∈ good, mass i * corr i) + ∑ i ∈ bad, mass i * corr i)
    (hbudget : M * (∑ i ∈ bad, mass i) ≤ ε) :
    ∃ i ∈ good, T - ε ≤ corr i := by
  obtain ⟨i, hi, hmax⟩ := good.exists_max_image corr hne
  have hgm : (∑ j ∈ good, mass j) ≤ 1 := by
    have := Finset.sum_nonneg (s := bad) (fun j _ => hprob j)
    linarith
  have hgc : (∑ j ∈ good, mass j * corr j) ≤ corr i := calc
    _ ≤ ∑ j ∈ good, mass j * corr i := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hmax j hj) (hprob j)
    _ = (∑ j ∈ good, mass j) * corr i := (Finset.sum_mul ..).symm
    _ ≤ 1 * corr i := mul_le_mul_of_nonneg_right hgm (hgood i hi)
    _ = corr i := one_mul _
  have hbc : (∑ j ∈ bad, mass j * corr j) ≤ ε := calc
    _ ≤ ∑ j ∈ bad, mass j * M := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hbad j hj) (hprob j)
    _ = (∑ j ∈ bad, mass j) * M := (Finset.sum_mul ..).symm
    _ ≤ ε := by simpa [mul_comm] using hbudget
  exact ⟨i, hi, by linarith⟩

/-- The total mass of the frequencies whose entire chosen support is retained. -/
noncomputable def kept {ι γ : Type*} [DecidableEq γ] (F : Finset ι)
    (support : ι → Finset γ) (weight : ι → ℝ) (chosen : Finset γ) : ℝ :=
  ∑ i ∈ F, if support i ⊆ chosen then weight i else 0

/-- Exact weighted hypergeometric double count, before dividing by the number
of samples. It allows different subset sizes and overlapping frequency supports. -/
theorem total_kept {ι γ : Type*} [DecidableEq γ] (F : Finset ι) (pool : Finset γ)
    (r : ℕ) (support : ι → Finset γ) (weight : ι → ℝ)
    (inside : ∀ i ∈ F, support i ⊆ pool) (small : ∀ i ∈ F, (support i).card ≤ r) :
    (∑ U ∈ pool.powersetCard r, kept F support weight U) =
      ∑ i ∈ F, ((pool.card - (support i).card).choose (r - (support i).card) : ℝ) *
        weight i := by
  classical
  unfold kept
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  simp [Finset.card_filter_powersetCard_subset (support i) pool r (inside i hi) (small i hi)]

/-- Some size-r generator set retains at least the exact uniform-sampling
expectation. All terms are multiplied by the sample count to avoid division. -/
theorem choose_generators {ι γ : Type*} [DecidableEq γ] (F : Finset ι) (pool : Finset γ)
    (r : ℕ) (support : ι → Finset γ) (weight : ι → ℝ) (hr : r ≤ pool.card)
    (inside : ∀ i ∈ F, support i ⊆ pool) (small : ∀ i ∈ F, (support i).card ≤ r) :
    ∃ U ⊆ pool, U.card = r ∧
      (∑ i ∈ F, ((pool.card - (support i).card).choose (r - (support i).card) : ℝ) *
        weight i) ≤ (pool.card.choose r : ℝ) * kept F support weight U := by
  classical
  obtain ⟨U, hU, hmax⟩ := (pool.powersetCard r).exists_max_image (kept F support weight)
    (Finset.powersetCard_nonempty.mpr hr)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
  refine ⟨U, hsub, hcard, ?_⟩
  rw [← total_kept F pool r support weight inside small]
  calc
    _ ≤ ∑ _ ∈ pool.powersetCard r, kept F support weight U :=
      Finset.sum_le_sum fun V hV => hmax V hV
    _ = _ := by simp [Finset.card_powersetCard]

/-- If every designated support uses at most h generators, this single
hypergeometric factor works for the total nonnegative mass. -/
theorem choose_sparse_generators {ι γ : Type*} [DecidableEq γ] (F : Finset ι)
    (pool : Finset γ) (h r : ℕ) (support : ι → Finset γ) (weight : ι → ℝ)
    (hr : r ≤ pool.card) (hh : h ≤ r) (hw : ∀ i ∈ F, 0 ≤ weight i)
    (inside : ∀ i ∈ F, support i ⊆ pool) (small : ∀ i ∈ F, (support i).card ≤ h) :
    ∃ U ⊆ pool, U.card = r ∧
      ((pool.card - h).choose (r - h) : ℝ) * (∑ i ∈ F, weight i) ≤
        (pool.card.choose r : ℝ) * kept F support weight U := by
  obtain ⟨U, hU, hcard, havg⟩ := choose_generators F pool r support weight hr inside
    (fun i hi => (small i hi).trans hh)
  refine ⟨U, hU, hcard, le_trans ?_ havg⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hw i hi)
  exact_mod_cast (show (pool.card - h).choose (r - h) ≤
      (pool.card - (support i).card).choose (r - (support i).card) from by
    have hs := small i hi
    rw [Nat.choose_symm_of_eq_add (show pool.card - h = (r - h) + (pool.card - r) by omega),
      Nat.choose_symm_of_eq_add (show pool.card - (support i).card =
        (r - (support i).card) + (pool.card - r) by omega)]
    exact Nat.choose_le_choose _ (by omega))

/-- The elementary lower estimate for the hypergeometric probability, written
over natural numbers after clearing both denominators. -/
theorem hypergeometric_power_bound (R r h : ℕ) (hh : h ≤ r) :
    R.choose r * (r + 1 - h) ^ h ≤ (R - h).choose (r - h) * R ^ h := calc
  _ ≤ R.choose r * r.descFactorial h := Nat.mul_le_mul_left _ (r.pow_sub_le_descFactorial h)
  _ = (R - h).choose (r - h) * R.descFactorial h := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = h.factorial * (R.choose r * r.choose h) := by ring
      _ = _ := by rw [Nat.choose_mul hh]; ring
  _ ≤ _ := Nat.mul_le_mul_left _ (R.descFactorial_le_pow h)

/-- The actual real-valued power bound used by the sparse-word selection
argument. There is no independence assumption on the designated supports. -/
theorem choose_sparse_generators_power {ι γ : Type*} [DecidableEq γ] (F : Finset ι)
    (pool : Finset γ) (h r : ℕ) (support : ι → Finset γ) (weight : ι → ℝ)
    (hp : 0 < pool.card) (hr : r ≤ pool.card) (hh : h ≤ r)
    (hw : ∀ i ∈ F, 0 ≤ weight i) (inside : ∀ i ∈ F, support i ⊆ pool)
    (small : ∀ i ∈ F, (support i).card ≤ h) :
    ∃ U ⊆ pool, U.card = r ∧
      (((r + 1 - h : ℕ) : ℝ) / pool.card) ^ h * (∑ i ∈ F, weight i) ≤
        kept F support weight U := by
  obtain ⟨U, hU, hcard, havg⟩ := choose_sparse_generators F pool h r support weight
    hr hh hw inside small
  refine ⟨U, hU, hcard, ?_⟩
  have hn : 0 < (pool.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hm : 0 < (pool.card : ℝ) := by exact_mod_cast hp
  have hratio : (((r + 1 - h : ℕ) : ℝ) / pool.card) ^ h ≤
      ((pool.card - h).choose (r - h) : ℝ) / pool.card.choose r := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hm _) hn]
    exact_mod_cast (show (r + 1 - h) ^ h * pool.card.choose r ≤
        (pool.card - h).choose (r - h) * pool.card ^ h by
      simpa only [Nat.mul_comm (pool.card.choose r)] using
        hypergeometric_power_bound pool.card r h hh)
  refine (mul_le_mul_of_nonneg_right hratio (Finset.sum_nonneg hw)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  simpa [mul_comm] using havg

end SparseFrequencySelection

#print axioms SparseFrequencySelection.good_correlation
#print axioms SparseFrequencySelection.total_kept
#print axioms SparseFrequencySelection.choose_generators
#print axioms SparseFrequencySelection.choose_sparse_generators
#print axioms SparseFrequencySelection.hypergeometric_power_bound
#print axioms SparseFrequencySelection.choose_sparse_generators_power
