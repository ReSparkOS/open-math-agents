import RefinedRowGeometry

/-! The three old physical polygons at cut 31/24 and variable EHPS gap. -/
namespace CriticalCutOld
open RefinedRowGeometry (Pt unitOpen)

def oldCases (e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 2/3<p.1+p.2 ∧ p.1+p.2<7/6) ∨
  (1/2<p.1 ∧ p.2<1/2 ∧ 7/6+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 7/6+e<p.1+p.2 ∧ 3/2+e<2*p.1+p.2)

def P (e : ℝ) (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<31/24 ∧ oldCases e p

theorem unit {e : ℝ} {p : Pt} (h : P e p) : unitOpen p := h.1

end CriticalCutOld
