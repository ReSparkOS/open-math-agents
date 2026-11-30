import FlatCornerData
import ParametricSlantOld

/-! The constant wall belongs to the parameterized EHPS old-height theorem. -/
namespace FlatCornerOld
open FlatCornerGeometry
noncomputable section

def frame : ParametricSlantOld.Frame where
  A := 7/12
  B := 13/12
  c := 29/24
  modulus := 1
  tau := fun _ => ξ
  modulusPos := by norm_num
  half := by norm_num
  noCarry := by norm_num
  wallNonneg := by intro s _ _; norm_num [ξ,ε]
  wallCap := by intro s _ h; dsimp [ξ,ε]; linarith only [h]
  wallSteps := by intro s t _ st _; constructor <;> linarith only [st]

theorem toFrame {p : Pt} (hp : P p) : ParametricSlantOld.P frame ε p := by
  refine ⟨hp.1,hp.2.1,?_⟩
  rcases hp.2.2 with h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1⟩
  · exact Or.inr (Or.inl h)
  · right; right
    simpa only [frame,one_mul] using h

abbrev M := ParametricSlantOld.M ε
abbrev oldHeight := ParametricSlantOld.oldHeight ε

theorem old_bounds (p : Pt) (hp : P p) : 0≤oldHeight p ∧ oldHeight p≤M :=
  ParametricSlantOld.old_bounds p (toFrame hp)

theorem old_gain {x y z : Pt} (hx : P x) (hy : P y) (hz : P z) (row : ModRow x y z) :
    RefinedTileHeight.chord x z ≤ oldHeight x + oldHeight z - 2*oldHeight y :=
  ParametricSlantOld.old_gain (by norm_num [ε]) (by norm_num [ε])
    (toFrame hx) (toFrame hy) (toFrame hz) row

#print axioms old_gain
#print axioms old_bounds
end
end FlatCornerOld

