import RefinedRowGeometry

/-! Fixed rational constants, old polygons and the two unrestricted odd strips. -/
namespace FlatCornerGeometry
abbrev Pt := RefinedRowGeometry.Pt
abbrev unitOpen := RefinedRowGeometry.unitOpen
noncomputable abbrev lift := RefinedRowGeometry.lift
abbrev ModRow := RefinedRowGeometry.ModRow
noncomputable abbrev a := RefinedRowGeometry.a
noncomputable def b (w : Pt) : ℝ := 1-w.2
noncomputable def n (w : Pt) : ℝ := w.1+w.2-17/12
noncomputable def ε : ℝ := 1/1000000000
noncomputable def ξ : ℝ := 2*ε
noncomputable def δ : ℝ := 3/67
noncomputable def C0 : ℝ := 7/12-ξ
noncomputable def C : ℝ := 7/12-ε

def P (p : Pt) : Prop := unitOpen p ∧ p.1+p.2<29/24 ∧
  ((1/2<p.1 ∧ 7/12<p.1+p.2 ∧ p.1+p.2<13/12 ∧ δ<p.1-1/2+(p.1+p.2-7/12)) ∨
   (1/2<p.1 ∧ p.2<1/2-ξ ∧ 13/12+ε<p.1+p.2) ∨
   (p.1<1/2 ∧ 1/2<p.2 ∧ 13/12+ε<p.1+p.2 ∧ 3/2+ε-ξ<2*p.1+p.2))

def strip (w : Pt) : Prop := unitOpen w ∧ ε<n w ∧ n w<3/8 ∧ a w<1/2 ∧
    (n w<1/4 ∨ n w-1/4+(1/12+ξ-δ)<a w)
def Q (patch : Pt → Prop) (w : Pt) (i j : ℤ) : Prop :=
  strip w ∧ ((i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j=0 ∧ patch w))

end FlatCornerGeometry
