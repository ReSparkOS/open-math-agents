import FlatZeroCycleArea
import FlatZeroCycleRegion

/-! Every admissible extension retaining the flat tile misses an explicit
open region of this exact area, even with a completely new real height. -/
namespace FlatZeroForbiddenArea
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch)
open FlatZeroCycleArea (region volume_region)
open OrderedHeightRows (pays)
open MeasureTheory Set
noncomputable section

theorem excluded {S : Set Pt} (kept : {p | tile scorePatch p}⊆S) (adm : ∃ H, pays S H) :
    Disjoint region S := by
  apply Set.disjoint_left.mpr
  intro p hp used
  rcases hp with ⟨yl,yu,xl,xu⟩
  let x := 1-2*p.1
  let y := 2*p.1+2*p.2-17/12
  have eqn : lift (FlatZeroCycleRegion.base x y) 0 0=p := by
    ext <;> simp [x,y,FlatZeroCycleRegion.base,lift,RefinedRowGeometry.lift] <;> ring
  apply FlatZeroCycleRegion.no_height (x:=x) (y:=y) yl yu (by simpa only [ξ] using xl) xu kept _ adm
  rwa [eqn]

theorem certified_area {S : Set Pt} (kept : {p | tile scorePatch p}⊆S) (adm : ∃ H, pays S H) :
    Disjoint region S ∧ volume region = ENNReal.ofReal (240624969100000603/964800000000000000000) :=
  ⟨excluded kept adm,volume_region⟩

#print axioms excluded
#print axioms certified_area
end
end FlatZeroForbiddenArea

