import Mathlib.Tactic

/-! Changing a single site of a mask changes the normalized density, pair count,
and ordered progression count by at most 1/Q, 2/Q, and 3/Q respectively. -/

namespace CubicSiftSamplingStabilityAudit
open scoped BigOperators

private lemma product_diff {a b c d : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*d + a*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*d| + |a*(b-d)| := abs_add_le _ _
    _ = |a-c| * d + a * |b-d| := by simp [abs_mul,abs_of_nonneg ha,abs_of_nonneg hd]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd')
      (mul_le_of_le_one_left (abs_nonneg _) ha')

private lemma triple_diff {a b c d e f : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    |a*b*c-d*e*f| ≤ |a-d|+|b-e|+|c-f| := by
  have h := product_diff (c := d*e) (b := c) (mul_nonneg ha hb)
    (mul_le_one₀ ha' hb hb') hf hf'
  exact h.trans (by linarith [product_diff (b := b) (c := d) ha ha' he he'])

variable {G : Type*} [Fintype G] [AddCommGroup G]

private lemma shift_add (v : G → ℝ) (t : G) : ∑ x, v (x+t) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.addRight t) v

private lemma shift_sub (v : G → ℝ) (t : G) : ∑ x, v (x-t) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.subRight t) v

private lemma raw_diff (f g : G → ℝ) (t : G)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(∑ x, f x*f (x+t)) - ∑ x, g x*g (x+t)| ≤ 2*(∑ x, |f x-g x|) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |f x*f (x+t) - g x*g (x+t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (|f x-g x| + |f (x+t)-g (x+t)|) :=
      Finset.sum_le_sum (fun x _ => product_diff (hf x).1 (hf x).2 (hg _).1 (hg _).2)
    _ = _ := by rw [Finset.sum_add_distrib, shift_add (fun x => |f x-g x|) t]; ring

private lemma raw_rows (f g : G → ℝ) (t : G)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(∑ x, f (x-t)*f x*f (x+t)) - ∑ x, g (x-t)*g x*g (x+t)| ≤
      3*(∑ x, |f x-g x|) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |f (x-t)*f x*f (x+t) - g (x-t)*g x*g (x+t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (|f (x-t)-g (x-t)| + |f x-g x| + |f (x+t)-g (x+t)|) :=
      Finset.sum_le_sum (fun x _ => triple_diff (hf _).1 (hf _).2 (hf _).1 (hf _).2
        (hg _).1 (hg _).2 (hg _).1 (hg _).2)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        shift_sub (fun x => |f x-g x|) t, shift_add (fun x => |f x-g x|) t]
      ring

omit [AddCommGroup G] in
private lemma single_site (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (i : G) (h : ∀ x, x ≠ i → f x = g x) : ∑ x, |f x-g x| ≤ 1 := by
  classical
  calc
    _ = |f i-g i| := Finset.sum_eq_single i (fun x _ hx => by simp [h x hx])
        (fun hend => (hend (Finset.mem_univ _)).elim)
    _ ≤ _ := abs_le.mpr ⟨by linarith [(hf i).1,(hg i).2], by linarith [(hf i).2,(hg i).1]⟩

/-- The standard normalized bounded differences, simultaneously for all shifts.
The two real-valued masks may agree at the changed site as well. -/
theorem single_change (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (i : G) (h : ∀ x, x ≠ i → f x = g x) :
    let Q : ℝ := Fintype.card G
    |(∑ x, f x)/Q - (∑ x, g x)/Q| ≤ 1/Q ∧
    (∀ t, |(∑ x, f x*f (x+t))/Q - (∑ x, g x*g (x+t))/Q| ≤ 2/Q) ∧
    |(∑ x, ∑ t, f (x-t)*f x*f (x+t))/Q^2 -
     (∑ x, ∑ t, g (x-t)*g x*g (x+t))/Q^2| ≤ 3/Q := by
  let Q : ℝ := Fintype.card G
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have small := single_site f g hf hg i h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hQ, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans small) hQ.le
  · intro t
    rw [← sub_div, abs_div, abs_of_pos hQ]
    apply div_le_div_of_nonneg_right _ hQ.le
    linarith [raw_diff f g t hf hg]
  · rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hQ)]
    rw [Finset.sum_comm (f := fun x t => f (x-t)*f x*f (x+t)),
      Finset.sum_comm (f := fun x t => g (x-t)*g x*g (x+t)), ← Finset.sum_sub_distrib]
    apply (div_le_iff₀ (sq_pos_of_pos hQ)).mpr
    have r (t : G) :
        |(∑ x, f (x-t)*f x*f (x+t)) - ∑ x, g (x-t)*g x*g (x+t)| ≤ 3 := by
      linarith [raw_rows f g t hf hg]
    calc
      _ ≤ ∑ t, |(∑ x, f (x-t)*f x*f (x+t)) - ∑ x, g (x-t)*g x*g (x+t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : G, (3:ℝ) := Finset.sum_le_sum (fun t _ => r t)
      _ = _ := by simp; field_simp; rfl

#print axioms single_change

end CubicSiftSamplingStabilityAudit
