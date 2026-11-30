import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

/-! An explicit potential for midpoint heights on a subset of an integer interval.
Every shorter step that hits a missing site decreases the potential's second difference. -/
namespace DenseIntervalPotential
open Finset

def twicePotential (H : Finset ℤ) (center x : ℤ) : ℤ :=
  (x-center)^2-3*∑ z ∈ H, |x-z|

private def bend (x d z : ℤ) : ℤ := |x-d-z|+|x+d-z|-2*|x-z|

private theorem bend_nonneg (x d z : ℤ) : 0≤bend x d z := by
  have h := abs_add_le (x-d-z) (x+d-z)
  rw [show (x-d-z)+(x+d-z)=2*(x-z) by ring,abs_mul] at h
  norm_num at h
  unfold bend
  linarith

private theorem bend_hit {x d j z : ℤ} (hj : 0≤j) (hjd : j≤d)
    (hz : z=x-j ∨ z=x+j) : bend x d z=2*(d-j) := by
  rcases hz with rfl|rfl <;> unfold bend
  · rw [abs_of_nonpos (show x-d-(x-j)≤0 by omega),abs_of_nonneg (show 0≤x+d-(x-j) by omega),
      abs_of_nonneg (show 0≤x-(x-j) by omega)]
    ring
  · rw [abs_of_nonpos (show x-d-(x+j)≤0 by omega),abs_of_nonneg (show 0≤x+d-(x+j) by omega),
      abs_of_nonpos (show x-(x+j)≤0 by omega)]
    ring

private theorem triangular (k : ℕ) :
    (∑ i ∈ range k, 2*((k:ℤ)-i))=(k:ℤ)*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ i : ℕ, 2*((k:ℤ)+1-i)=2*((k:ℤ)-i)+2 by intro i; ring]
    rw [sum_add_distrib,ih]
    simp
    ring

/-- At the first live step d, each pair at positive shorter distance hits H.
The finite difference is at most 2d²−3d(d−1), with twice-potential normalization. -/
theorem difference_bound {H : Finset ℤ} {x center : ℤ} {d : ℕ} (hd : 0<d)
    (hit : ∀ j : ℕ, 0<j → j<d → x-j∈H ∨ x+j∈H) :
    twicePotential H center (x-d)+twicePotential H center (x+d)-2*twicePotential H center x
      ≤ 2*(d:ℤ)^2-3*(d:ℤ)*(d-1) := by
  classical
  cases d with
  | zero => omega
  | succ k =>
    let f (i : ℕ) : ℤ := if x-(i+1:ℕ)∈H then x-(i+1:ℕ) else x+(i+1:ℕ)
    have loc (i : ℕ) : f i=x-(i+1:ℕ) ∨ f i=x+(i+1:ℕ) := by
      dsimp [f]; split <;> simp_all
    have fmem {i : ℕ} (hi : i∈range k) : f i∈H := by
      have both := hit (i+1) (by omega) (by have := mem_range.mp hi; omega)
      dsimp [f]; split <;> tauto
    have inj : Function.Injective f := by
      intro i j eq
      rcases loc i with u|u <;> rcases loc j with v|v <;> rw [u,v] at eq <;> omega
    have subset : (range k).image f ⊆ H := by
      intro z hz
      rcases mem_image.mp hz with ⟨i,hi,rfl⟩
      exact fmem hi
    have amount : (∑ z ∈ (range k).image f, bend x (k+1) z)=(k:ℤ)*(k+1) := by
      rw [sum_image (fun i _ j _ eq => inj eq)]
      rw [←triangular k]
      apply sum_congr rfl
      intro i hi
      have hl := mem_range.mp hi
      rw [bend_hit (j:=((i+1:ℕ):ℤ)) (by omega) (by omega) (loc i)]
      push_cast
      ring
    have covered := sum_le_sum_of_subset_of_nonneg subset
      (fun z _ _ => bend_nonneg x (k+1) z)
    rw [amount] at covered
    unfold bend at covered
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at covered
    unfold twicePotential
    push_cast
    nlinarith only [covered]

theorem local_unit_gap {H : Finset ℤ} {x center : ℤ} {d : ℕ} (hd : 0<d)
    (hit : ∀ j : ℕ, 0<j → j<d → x-j∈H ∨ x+j∈H) :
    twicePotential H center (x-d)+twicePotential H center (x+d)-2*twicePotential H center x ≤ 2 := by
  have q := difference_bound (center:=center) hd hit
  by_cases h : d=1
  · subst d; simpa using q
  · have hh : 2≤(d:ℤ) := by omega
    nlinarith only [q,mul_nonneg (show 0≤(d:ℤ)-1 by omega) (show 0≤(d:ℤ)-2 by omega)]

#print axioms difference_bound
#print axioms local_unit_gap
end DenseIntervalPotential
