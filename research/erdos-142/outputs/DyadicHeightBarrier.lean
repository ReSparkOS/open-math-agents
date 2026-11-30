import Mathlib.Tactic

/-! Iterated midpoint inequalities control exact dyadic averages on an arbitrary
midpoint-closed planar chart, with no regularity hypotheses on the height. -/
namespace DyadicHeightBarrier
abbrev Pt := ℝ × ℝ
def blend (p q : Pt) (t : ℝ) : Pt :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

private theorem left_half (p q : Pt) (t : ℝ) :
    blend p (blend p q t) (1/2) = blend p q (t/2) := by
  ext <;> simp [blend] <;> ring

private theorem right_half (p q : Pt) (t : ℝ) :
    blend (blend p q t) q (1/2) = blend p q ((1+t)/2) := by
  ext <;> simp [blend] <;> ring

theorem dyadic {P : Pt → Prop}
    (closed : ∀ x y, P x → P y → P (blend x y (1/2))) {p q : Pt}
    (hp : P p) (hq : P q) (n k : ℕ) (hk : k≤2^n) :
    P (blend p q ((k : ℝ)/(2:ℝ)^n)) := by
  induction n generalizing k with
  | zero =>
    have cases : k=0 ∨ k=1 := by norm_num at hk; omega
    rcases cases with rfl | rfl <;> simpa [blend] using (by first | exact hp | exact hq : P _)
  | succ n ih =>
    by_cases left : k≤2^n
    · have m := closed _ _ hp (ih k left)
      rw [left_half] at m
      convert m using 2
      rw [pow_succ]
      ring
    · have kl : 2^n≤k := Nat.le_of_not_ge left
      have sub : k-2^n≤2^n := by rw [pow_succ] at hk; omega
      have m := closed _ _ (ih (k-2^n) sub) hq
      rw [right_half] at m
      have cast : ((k-2^n:ℕ) : ℝ) = (k:ℝ)-(2:ℝ)^n := by rw [Nat.cast_sub kl]; push_cast; rfl
      rw [cast] at m
      have positive : (2:ℝ)^n≠0 := by positivity
      have iden : ((k:ℝ)/(2:ℝ)^(n+1)) = (1+((k:ℝ)-2^n)/2^n)/2 := by
        rw [pow_succ]; field_simp; ring
      rwa [iden]

theorem strict_barrier {T : Set Pt} (height : Pt → ℝ)
    (closed : ∀ x ∈ T, ∀ y ∈ T, blend x y (1/2) ∈ T)
    (gain : ∀ x ∈ T, ∀ y ∈ T, 2*height (blend x y (1/2)) ≤ height x+height y)
    {p q : Pt} (hp : p∈T) (hq : q∈T) {level : ℝ}
    (lp : height p<level) (lq : height q<level) (n k : ℕ) (hk : k≤2^n) :
    height (blend p q ((k:ℝ)/(2:ℝ)^n))<level := by
  have step (x y : Pt) (hx : x∈T ∧ height x<level) (hy : y∈T ∧ height y<level) :
      blend x y (1/2)∈T ∧ height (blend x y (1/2))<level :=
    ⟨closed x hx.1 y hy.1,by linarith only [gain x hx.1 y hy.1,hx.2,hy.2]⟩
  exact (dyadic step ⟨hp,lp⟩ ⟨hq,lq⟩ n k hk).2

#print axioms dyadic
#print axioms strict_barrier
end DyadicHeightBarrier

