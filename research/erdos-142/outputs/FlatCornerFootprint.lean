import FlatCornerData
import ParametricSlantOld

/-! The fixed flat-wall tile and the permitted zero-tag region. -/
namespace FlatCornerTile
open FlatCornerGeometry
noncomputable section

def tile (patch : Pt → Prop) (p : Pt) : Prop :=
  P p ∨ ∃ w i j, Q patch w i j ∧ p=lift w i j

def shoulder (x : ℝ) : ℝ := max (1/4) (1/4+x-(1/12+ξ-δ))
def roof (x : ℝ) : ℝ := min (7/12-x) (min (3/8) (shoulder x))

def scorePatch (w : Pt) : Prop :=
  (1+ε)*roof (a w/2)*(C-a w) < n w*(C-a w/2)

theorem measurable_scorePatch : MeasurableSet {w : Pt | scorePatch w} := by
  unfold scorePatch roof shoulder n a RefinedRowGeometry.a
  apply measurableSet_lt <;> fun_prop

end
end FlatCornerTile

