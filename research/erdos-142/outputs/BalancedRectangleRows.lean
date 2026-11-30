import Mathlib.Tactic

/-! Explicit modular rows at the mean squared height of the open 3/5 by 1/2 rectangle. -/
namespace BalancedRectangleRows

abbrev Pt := ℚ × ℚ
structure Row where
  left : Pt
  mid : Pt
  right : Pt
  wrapX : ℤ
  wrapY : ℤ
  deriving DecidableEq

def inside (p : Pt) : Prop := 0 < p.1 ∧ p.1 < 3/5 ∧ 0 < p.2 ∧ p.2 < 1/2
instance (p : Pt) : Decidable (inside p) := by unfold inside; infer_instance

def valid (r : Row) : Prop :=
  inside r.left ∧ inside r.mid ∧ inside r.right ∧
  r.left.1+r.right.1-2*r.mid.1 = r.wrapX ∧
  r.left.2+r.right.2-2*r.mid.2 = r.wrapY

instance (r : Row) : Decidable (valid r) := by unfold valid; infer_instance

def sq (p : Pt) : ℚ := p.1^2+p.2^2

def ordinaryPair (i : ℕ) : List Row :=
  let a := (i : ℚ)/960
  [⟨(a,1/8),(a,1/4),(a,3/8),0,0⟩,
   ⟨(a,3/8),(a,1/4),(a,1/8),0,0⟩]

def pattern : List Row :=
  ⟨(1/32,1/4),(17/32,1/4),(1/32,1/4),-1,0⟩ ::
  [342,342,342,342,342,220,224,453,463].flatMap ordinaryPair

def total (f : Row → Pt) : ℚ := (pattern.map (fun r => sq (f r))).sum

theorem balanced_at_mean :
    pattern.length = 19 ∧
    (∀ r ∈ pattern, valid r) ∧
    (∃ r ∈ pattern, r.left ≠ r.right) ∧
    total Row.left = 19*(61/300) ∧
    total Row.mid = 19*(61/300) ∧
    total Row.right = 19*(61/300) := by
  decide +kernel

#print axioms balanced_at_mean

end BalancedRectangleRows

