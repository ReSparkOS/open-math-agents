import FlatZeroCycleRegion

/-! Four translates from the horizontal period-five group contradict every
possible height, throughout a positive-area open range of new zero tags. -/
namespace FlatFiveRegion
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch)
open FlatZeroCycleRegion (base hor)
open OrderedHeightRows (pays)
open RefinedTileHeight (chord)
noncomputable section

def candidate (x y : ℝ) : Prop :=
  1/5<x ∧ x<2/5 ∧ ε<y ∧ y<7/40 ∧
    (y<1/20 ∨ y+3/20+(1/12+ξ-δ)<x)

theorem partners {x y : ℝ} (inside : candidate x y) :
    strip (base x y) ∧ P (hor (lift (base x y) 0 0) (1/5)) ∧
    P (hor (lift (base x y) 0 0) (2/5)) ∧
    Q scorePatch (base (x-1/5) (y+1/5)) 1 0 ∧
    hor (lift (base x y) 0 0) (3/5) = lift (base (x-1/5) (y+1/5)) 1 0 := by
  rcases inside with ⟨xl,xu,yl,yu,mode⟩
  dsimp [ξ,δ,ε] at yl mode
  constructor
  · refine ⟨?_,?_,?_,?_,Or.inl ?_⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,base,n,a,RefinedRowGeometry.a,ε] <;>
      repeat' first | apply And.intro | linarith
  constructor
  · refine ⟨?_,?_,Or.inl ⟨?_,?_,?_,?_⟩⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,hor,base,lift,RefinedRowGeometry.lift,δ] <;>
      norm_num <;> repeat' first | apply And.intro | linarith
  constructor
  · refine ⟨?_,?_,Or.inr (Or.inl ⟨?_,?_,?_⟩)⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,hor,base,lift,RefinedRowGeometry.lift,ξ,ε] <;>
      norm_num <;> repeat' first | apply And.intro | linarith
  constructor
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,Or.inl ⟨rfl,rfl⟩⟩ <;>
      dsimp [unitOpen,RefinedRowGeometry.unitOpen,base,n,a,RefinedRowGeometry.a,ε,ξ,δ] <;>
      repeat' first | apply And.intro | linarith
    rcases mode with m | m
    · left; linarith
    · right; linarith
  · ext <;> simp [hor,base,lift,RefinedRowGeometry.lift] <;> ring

theorem four_row_contradiction (p : Pt) {S : Set Pt} (p₀ : p∈S)
    (p₁ : hor p (1/5)∈S) (p₂ : hor p (2/5)∈S) (p₃ : hor p (3/5)∈S) :
    ¬ ∃ H, pays S H := by
  let b := hor p (1/5)
  let c := hor p (2/5)
  let d := hor p (3/5)
  have r₀ : ModRow c p d := by refine ⟨1,0,?_,?_⟩ <;> dsimp [hor,c,d] <;> push_cast <;> ring
  have r₁ : ModRow p b c := by refine ⟨0,0,?_,?_⟩ <;> dsimp [hor,b,c] <;> push_cast <;> ring
  have r₂ : ModRow b c d := by refine ⟨0,0,?_,?_⟩ <;> dsimp [hor,b,c,d] <;> push_cast <;> ring
  have r₃ : ModRow p d b := by refine ⟨-1,0,?_,?_⟩ <;> dsimp [hor,b,d] <;> push_cast <;> ring
  have total : chord c d + chord p c + chord b d + chord p b = 2/5 := by
    dsimp [chord,hor,b,c,d]; ring
  rintro ⟨H,h⟩
  linarith only [h _ p₂ _ p₀ _ p₃ r₀,h _ p₀ _ p₁ _ p₂ r₁,
    h _ p₁ _ p₂ _ p₃ r₂,h _ p₀ _ p₃ _ p₁ r₃,total]

theorem no_height {x y : ℝ} (inside : candidate x y) {S : Set Pt}
    (kept : {p | tile scorePatch p}⊆S) (used : lift (base x y) 0 0∈S) :
    ¬ ∃ H, pays S H := by
  obtain ⟨_,o₁,o₂,tag,eqn⟩ := partners inside
  exact four_row_contradiction _ used (kept (Or.inl o₁)) (kept (Or.inl o₂))
    (kept (Or.inr ⟨_,1,0,tag,eqn⟩))

theorem board_point {S : Set Pt} (kept : {p | tile scorePatch p}⊆S)
    (used : ((45/120,43/120) : Pt) ∈ S) : ¬ ∃ H, pays S H := by
  apply no_height (x:=1/4) (y:=1/20) (by norm_num [candidate,ξ,δ,ε]) kept
  convert used using 1 <;> norm_num [base,lift,RefinedRowGeometry.lift]

#print axioms partners
#print axioms four_row_contradiction
#print axioms no_height
#print axioms board_point
end
end FlatFiveRegion

