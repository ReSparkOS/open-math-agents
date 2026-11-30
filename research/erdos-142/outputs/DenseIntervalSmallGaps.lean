import DenseIntervalSpan
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Deleting one middle per low-gain row leaves a unit-gain interval. -/
namespace DenseIntervalSmallGaps
open Finset

/-- Every bounded real score on an almost full interval has low-gain middles.
The conclusion charges both the original holes and the set of low-gain middles. -/
theorem many_holes_or_low_middles (m : ℤ) (A E : Finset ℤ) (H : ℤ → ℝ) (B : ℝ)
    (hm : 16 ≤ m) (sub : A ⊆ Icc 0 (m-1))
    (bound : ∀ a ∈ A, 0 ≤ H a ∧ H a ≤ B)
    (covers : ∀ x ∈ A, ∀ d : ℕ, 0 < d → x-d ∈ A → x+d ∈ A →
      H (x-d) + H (x+d) - 2*H x ≤ 1 → x ∈ E)
    (range_small : 32*(2*B+1) < (m : ℝ)^2) :
    m < 32*(((Icc 0 (m-1) \ A).card : ℤ) + (E.card : ℤ)) := by
  classical
  by_contra! few
  let T := A \ E
  have tsub : T ⊆ A := sdiff_subset
  have holes : Icc 0 (m-1) \ T ⊆ (Icc 0 (m-1) \ A) ∪ E := by
    intro a ha
    have p := mem_sdiff.mp ha
    by_cases haA : a ∈ A
    · exact mem_union_right _ (by
        by_contra h
        exact p.2 (mem_sdiff.mpr ⟨haA,h⟩))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨p.1,haA⟩)
  have card_le := (card_le_card holes).trans (card_union_le _ _)
  have dense : 32*((Icc 0 (m-1) \ T).card : ℤ) ≤ m := by omega
  let f (a : ℤ) : ℤ := ⌊2*H a⌋
  have f_le (a : ℤ) : (f a : ℝ) ≤ 2*H a := Int.floor_le _
  have lt_f (a : ℤ) : 2*H a < (f a : ℝ)+1 := Int.lt_floor_add_one _
  have gain (x : ℤ) (hx : x ∈ T) (d : ℕ) (hd : 0 < d)
      (hl : x-d ∈ T) (hr : x+d ∈ T) :
      1 ≤ f (x-d)+f (x+d)-2*f x := by
    have strict : 1 < H (x-d)+H (x+d)-2*H x := by
      by_contra! small
      exact (mem_sdiff.mp hx).2 (covers x (tsub hx) d hd (tsub hl) (tsub hr) small)
    have pos : (0 : ℝ) < (f (x-d):ℝ)+(f (x+d):ℝ)-2*(f x:ℝ) := by
      linarith [lt_f (x-d),lt_f (x+d),f_le x]
    have pos' : (0:ℤ) < f (x-d)+f (x+d)-2*f x := by exact_mod_cast pos
    omega
  obtain ⟨x,hx,y,hy,span⟩ := DenseIntervalSpan.dense_interval_span
    m T f hm (tsub.trans sub) dense gain
  have cast_span : (m:ℝ)^2 ≤ 32*((f y:ℝ)-(f x:ℝ)) := by exact_mod_cast span
  linarith [(bound x (tsub hx)).1,(bound y (tsub hy)).2,lt_f x,f_le y]

#print axioms many_holes_or_low_middles
end DenseIntervalSmallGaps

