import SeamPoleMass
import RefinedTileHeight

namespace SeamSevenPointBarrier
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
noncomputable section

/-- Closed rectangle in physical coordinates of the proposed 01 point. -/
def patch (q : Pt) : Prop :=
  255/1000 ≤ q.1 ∧ q.1 ≤ 269/1000 ∧ 5001/10000 ≤ q.2 ∧ q.2 ≤ 504/1000

def p0 (q : Pt) : Pt := (q.1+(0:ℝ)/18,q.2+(0:ℝ)/18)
def p1 (q : Pt) : Pt := (q.1+(2:ℝ)/18,q.2+(-8:ℝ)/18)
def p2 (q : Pt) : Pt := (q.1+(4:ℝ)/18,q.2+(2:ℝ)/18)
def p3 (q : Pt) : Pt := (q.1+(6:ℝ)/18,q.2+(-6:ℝ)/18)
def p4 (q : Pt) : Pt := (q.1+(7:ℝ)/18,q.2+(-1:ℝ)/18)
def p5 (q : Pt) : Pt := (q.1+(10:ℝ)/18,q.2+(-4:ℝ)/18)
def p6 (q : Pt) : Pt := (q.1+(11:ℝ)/18,q.2+(1:ℝ)/18)

/-- Any translated copy of the seven points forbids a squared-chord height. -/
theorem impossible (q : Pt) (H : Pt → ℝ) (S : Set Pt)
    (gain : ∀ a m b, a∈S → m∈S → b∈S → ModRow a m b → chord a b ≤ H a+H b-2*H m)
    (h0 : p0 q∈S) (h1 : p1 q∈S) (h2 : p2 q∈S) (h3 : p3 q∈S) (h4 : p4 q∈S) (h5 : p5 q∈S) (h6 : p6 q∈S) : False := by
  have r0 : ModRow (p4 q) (p0 q) (p6 q) := ⟨1,0,by dsimp [p4,p0,p6]; ring,by dsimp [p4,p0,p6]; ring⟩
  have c0 : chord (p4 q) (p6 q) = (20:ℝ)/324 := by unfold chord; dsimp [p4,p6]; ring
  have g0 := gain _ _ _ h4 h0 h6 r0
  rw [c0] at g0
  have r1 : ModRow (p0 q) (p1 q) (p2 q) := ⟨0,1,by dsimp [p0,p1,p2]; ring,by dsimp [p0,p1,p2]; ring⟩
  have c1 : chord (p0 q) (p2 q) = (20:ℝ)/324 := by unfold chord; dsimp [p0,p2]; ring
  have g1 := gain _ _ _ h0 h1 h2 r1
  rw [c1] at g1
  have r2 : ModRow (p1 q) (p2 q) (p3 q) := ⟨0,-1,by dsimp [p1,p2,p3]; ring,by dsimp [p1,p2,p3]; ring⟩
  have c2 : chord (p1 q) (p3 q) = (20:ℝ)/324 := by unfold chord; dsimp [p1,p3]; ring
  have g2 := gain _ _ _ h1 h2 h3 r2
  rw [c2] at g2
  have r3 : ModRow (p1 q) (p3 q) (p5 q) := ⟨0,0,by dsimp [p1,p3,p5]; ring,by dsimp [p1,p3,p5]; ring⟩
  have c3 : chord (p1 q) (p5 q) = (80:ℝ)/324 := by unfold chord; dsimp [p1,p5]; ring
  have g3 := gain _ _ _ h1 h3 h5 r3
  rw [c3] at g3
  have r4 : ModRow (p2 q) (p4 q) (p5 q) := ⟨0,0,by dsimp [p2,p4,p5]; ring,by dsimp [p2,p4,p5]; ring⟩
  have c4 : chord (p2 q) (p5 q) = (72:ℝ)/324 := by unfold chord; dsimp [p2,p5]; ring
  have g4 := gain _ _ _ h2 h4 h5 r4
  rw [c4] at g4
  have r5 : ModRow (p0 q) (p5 q) (p1 q) := ⟨-1,0,by dsimp [p0,p5,p1]; ring,by dsimp [p0,p5,p1]; ring⟩
  have c5 : chord (p0 q) (p1 q) = (68:ℝ)/324 := by unfold chord; dsimp [p0,p1]; ring
  have g5 := gain _ _ _ h0 h5 h1 r5
  rw [c5] at g5
  have r6 : ModRow (p0 q) (p6 q) (p2 q) := ⟨-1,0,by dsimp [p0,p6,p2]; ring,by dsimp [p0,p6,p2]; ring⟩
  have c6 : chord (p0 q) (p2 q) = (20:ℝ)/324 := by unfold chord; dsimp [p0,p2]; ring
  have g6 := gain _ _ _ h0 h6 h2 r6
  rw [c6] at g6
  linarith only [g0,g1,g2,g3,g4,g5,g6]

/-- The six companions belong to the actual finite G10 witness throughout the rectangle. -/
theorem retained (q : Pt) (hq : patch q) : p1 q∈SeamPoleMass.witness ∧ p2 q∈SeamPoleMass.witness ∧ p3 q∈SeamPoleMass.witness ∧ p4 q∈SeamPoleMass.witness ∧ p5 q∈SeamPoleMass.witness ∧ p6 q∈SeamPoleMass.witness := by
  rcases hq with ⟨xl,xr,yl,yr⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply Or.inr
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨1/4,382489248563/1000000000000,0,1/200000000,13/50,-17766666667/500000000000⟩,?_,?_⟩
    · simp [SeamPoleMass.cells]
    · norm_num [RationalTrapezoidMass.Cell.contains,p1] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]
  · apply Or.inl
    refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨3999999999981/9500000000000,1/2,-1,20500000000019/19000000000000,-1,23/19⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,p2] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]
    · dsimp [p2]; linarith only [xl,xr,yl,yr]
  · apply Or.inl
    refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨11/19,1,0,0,-1,41/38⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,p3] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]
    · dsimp [p3]; linarith only [xl,xr,yl,yr]
  · apply Or.inl
    refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨11000000000057/19000000000000,6750000000019/9500000000000,-1,20500000000019/19000000000000,0,249999999999/500000000000⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,p4] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]
    · dsimp [p4]; linarith only [xl,xr,yl,yr]
  · apply Or.inl
    refine ⟨Or.inl (Or.inl ?_),?_⟩
    · apply RationalTrapezoidMass.mem_window_iff.mpr
      refine ⟨⟨6750000000019/9500000000000,1,-1,20500000000019/19000000000000,-1,23/19⟩,?_,?_⟩
      · simp [HorizonCornerBase.cells]
      · norm_num [RationalTrapezoidMass.Cell.contains,p5] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]
    · dsimp [p5]; linarith only [xl,xr,yl,yr]
  · apply Or.inr
    apply RationalTrapezoidMass.mem_window_iff.mpr
    refine ⟨⟨3/4,882489248563/1000000000000,0,100000001/200000000,13/50,167233333333/500000000000⟩,?_,?_⟩
    · simp [SeamPoleMass.cells]
    · norm_num [RationalTrapezoidMass.Cell.contains,p6] <;> (repeat' constructor) <;> linarith only [xl,xr,yl,yr]

theorem no_extension (q : Pt) (hq : patch q) (S : Set Pt)
    (keep : SeamPoleMass.witness ⊆ S) (add : q∈S) (H : Pt → ℝ)
    (gain : ∀ a m b, a∈S → m∈S → b∈S → ModRow a m b → chord a b ≤ H a+H b-2*H m) : False := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := retained q hq
  exact impossible q H S gain (by simpa [p0] using add) (keep h1) (keep h2)
    (keep h3) (keep h4) (keep h5) (keep h6)

#print axioms impossible
#print axioms retained
#print axioms no_extension
end
end SeamSevenPointBarrier
