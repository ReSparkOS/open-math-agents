import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! On a fixed histogram, offsets attached to labels telescope on every row. -/
namespace BalancedHistogramRows
open Finset

theorem balanced_offset {n : ℕ} {ι : Type*} (d : ι → ℝ)
    (l m r : Fin n → ι)
    (left : ∀ f : ι → ℝ, ∑ j, f (l j) = ∑ j, f (m j))
    (right : ∀ f : ι → ℝ, ∑ j, f (r j) = ∑ j, f (m j)) :
    ∑ j, (d (l j) + d (r j) - 2*d (m j)) = 0 := by
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, left d, right d]
  ring

theorem certified_total {n : ℕ} {ι : Type*} (d b : ι → ℝ)
    (l m r : Fin n → ι) (gain : Fin n → ℝ)
    (left : ∀ f : ι → ℝ, ∑ j, f (l j) = ∑ j, f (m j))
    (right : ∀ f : ι → ℝ, ∑ j, f (r j) = ∑ j, f (m j))
    (row : ∀ j, b (m j) + d (l j) + d (r j) - 2*d (m j) ≤ gain j) :
    ∑ j, b (m j) ≤ ∑ j, gain j := by
  have le := sum_le_sum (s:=univ) (fun j _ => row j)
  have zero := balanced_offset d l m r left right
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at le zero
  linarith only [le,zero]

theorem three_label_filter {n : ℕ} (l m r : Fin n → Fin 3)
    (left : ∀ f : Fin 3 → ℝ, ∑ j, f (l j) = ∑ j, f (m j))
    (right : ∀ f : Fin 3 → ℝ, ∑ j, f (r j) = ∑ j, f (m j))
    (row : ∀ j, (l j).val + (r j).val = 2*(m j).val) :
    ∀ j, l j = m j ∧ r j = m j := by
  let d (i : Fin 3) : ℝ := (i.val : ℝ)^2
  let g (i : Fin n) := d (l i) + d (r i) - 2*d (m i)
  have gap (i : Fin n) : g i = ((l i).val - (m i).val : ℝ)^2
                                + ((r i).val - (m i).val : ℝ)^2 := by
    have eqn : ((l i).val : ℝ)+(r i).val=2*(m i).val := by exact_mod_cast row i
    dsimp [g,d]
    nlinarith only [congrArg (fun x : ℝ => 2*(m i).val*x) eqn]
  have nonneg (i : Fin n) : 0 ≤ g i := by rw [gap]; positivity
  have total : ∑ i, g i = 0 := balanced_offset d l m r left right
  intro j
  have each : g j = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp total j (mem_univ _)
  rw [gap] at each
  have zeroL : ((l j).val:ℝ) = (m j).val := by
    nlinarith only [each,sq_nonneg ((r j).val - (m j).val : ℝ),
      sq_nonneg ((l j).val - (m j).val : ℝ)]
  have zeroR : ((r j).val:ℝ) = (m j).val := by
    nlinarith only [each,sq_nonneg ((l j).val - (m j).val : ℝ),
      sq_nonneg ((r j).val - (m j).val : ℝ)]
  exact ⟨Fin.ext (by exact_mod_cast zeroL), Fin.ext (by exact_mod_cast zeroR)⟩

#print axioms balanced_offset
#print axioms certified_total
#print axioms three_label_filter
end BalancedHistogramRows

