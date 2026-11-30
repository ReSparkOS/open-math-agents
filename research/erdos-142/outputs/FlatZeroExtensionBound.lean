import FlatZeroOrderedHeight
import FlatZeroFloorGap

/-! The total room for new zero tags over the fixed flat-wall strip when
retained old heights lie below the retained odd-sheet heights. -/
namespace FlatZeroExtensionBound
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch)
open FlatZeroReturnPaths (base)
open FlatZeroOrderedHeight (odd)
open OrderedHeightRows (pays)
open MeasureTheory Set
noncomputable section

def additions (S : Set Pt) : Set Pt :=
  {p | p∈S ∧ ∃ x y : ℝ, strip (base (x,y)) ∧ p=lift (base (x,y)) 0 0 ∧ ¬scorePatch (base (x,y))}

theorem area_bound {S : Set Pt} {H : Pt → ℝ} (rows : pays S H)
    (kept : {p | tile scorePatch p} ⊆ S)
    (order : ∀ p, P p → ∀ r, strip (base r) → H p≤H (odd r)) :
    volume (additions S) ≤ ENNReal.ofReal (39*ε/56) := by
  apply FlatZeroFloorGap.physical_area
  rintro p ⟨used,x,y,st,rfl,out⟩
  refine ⟨x,y,st,rfl,out,?_⟩
  intro inside
  by_contra! low
  exact FlatZeroOrderedHeight.impossible rows kept order st inside low used

theorem below_seven_tenths_billionth {S : Set Pt} {H : Pt → ℝ} (rows : pays S H)
    (kept : {p | tile scorePatch p}⊆S)
    (order : ∀ p, P p → ∀ r, strip (base r) → H p≤H (odd r)) :
    volume (additions S) < ENNReal.ofReal (7/10000000000) := by
  apply lt_of_le_of_lt (area_bound rows kept order)
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
  norm_num [ε]

#print axioms area_bound
#print axioms below_seven_tenths_billionth
end
end FlatZeroExtensionBound

