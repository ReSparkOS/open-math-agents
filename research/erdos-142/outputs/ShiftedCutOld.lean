import RefinedRowGeometry

/-! The three old physical polygons at cut 245/192 and variable EHPS gap. -/
namespace ShiftedCutOld
open RefinedRowGeometry (Pt unitOpen)

def oldCases (e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 125/192<p.1+p.2 ∧ p.1+p.2<221/192) ∨
  (1/2<p.1 ∧ p.2<1/2 ∧ 221/192+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 221/192+e<p.1+p.2 ∧ 3/2+e<2*p.1+p.2)

def P (e : ℝ) (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<245/192 ∧ oldCases e p

theorem unit {e : ℝ} {p : Pt} (h : P e p) : unitOpen p := h.1

end ShiftedCutOld
