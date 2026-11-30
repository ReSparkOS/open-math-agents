import RefinedRowGeometry

/-! The three old physical polygons at cut 5/4 and variable EHPS gap. -/
namespace QuarterEdgeOld
open RefinedRowGeometry (Pt unitOpen)

def oldCases (e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 5/8<p.1+p.2 ∧ p.1+p.2<9/8) ∨
  (1/2<p.1 ∧ p.2<1/2 ∧ 9/8+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 9/8+e<p.1+p.2 ∧ 3/2+e<2*p.1+p.2)

def P (e : ℝ) (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<5/4 ∧ oldCases e p

theorem unit {e : ℝ} {p : Pt} (h : P e p) : unitOpen p := h.1

end QuarterEdgeOld
