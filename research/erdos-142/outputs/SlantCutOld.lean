import RefinedRowGeometry

/-! The three old physical polygons at cut 191/160 and variable EHPS gap. -/
namespace SlantCutOld
open RefinedRowGeometry (Pt unitOpen)

noncomputable def tau (s : ℝ) : ℝ := (1/256)*(11/20+2*(9/8)*(191/160-s))

def oldCases (e : ℝ) (p : Pt) : Prop :=
  (1/2<p.1 ∧ 67/112<p.1+p.2 ∧ p.1+p.2<123/112) ∨
  (1/2<p.1 ∧ p.2<1/2-tau (p.1+p.2) ∧ 123/112+e<p.1+p.2) ∨
  (p.1<1/2 ∧ 1/2<p.2 ∧ 123/112+e<p.1+p.2 ∧ 3/2+e-tau (p.1+p.2)<2*p.1+p.2)

def P (e : ℝ) (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<191/160 ∧ oldCases e p

theorem unit {e : ℝ} {p : Pt} (h : P e p) : unitOpen p := h.1

end SlantCutOld

