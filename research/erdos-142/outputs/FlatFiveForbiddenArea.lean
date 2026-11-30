import FlatFiveArea
import FlatFiveRegion
import FlatZeroForbiddenArea

/-! Planar area excluded by the disjoint horizontal period-three and period-five
patterns in every extension of the flat tile, regardless of its chosen height. -/
namespace FlatFiveForbiddenArea
open FlatCornerGeometry
open FlatCornerTile (tile scorePatch)
open OrderedHeightRows (pays)
open MeasureTheory Set
noncomputable section

theorem excluded {S : Set Pt} (kept : {p | tile scorePatch p} ⊆ S) (adm : ∃ H, pays S H) :
    Disjoint FlatFiveArea.region S := by
  apply Set.disjoint_left.mpr
  intro p hp used
  let x := 1-2*p.1
  let y := 2*p.1+2*p.2-17/12
  have ins : FlatFiveRegion.candidate x y := hp
  have eqn : lift (FlatZeroCycleRegion.base x y) 0 0=p := by
    ext <;> simp [x,y,FlatZeroCycleRegion.base,lift,RefinedRowGeometry.lift] <;> ring
  exact FlatFiveRegion.no_height ins kept (eqn.symm ▸ used) adm

theorem disjoint_patterns : Disjoint FlatZeroCycleArea.region FlatFiveArea.region := by
  apply Set.disjoint_left.mpr
  intro p h₃ h₅
  obtain ⟨lo,_,ba,_⟩ := h₃
  obtain ⟨_,ab,_⟩ := h₅
  dsimp [ξ,δ,ε] at lo ba ab
  linarith only [lo,ba,ab]

theorem combined {S : Set Pt} (kept : {p | tile scorePatch p}⊆S) (adm : ∃ H, pays S H) :
    Disjoint (FlatZeroCycleArea.region ∪ FlatFiveArea.region) S ∧
      volume (FlatZeroCycleArea.region ∪ FlatFiveArea.region) =
        ENNReal.ofReal (5635749860560000603/964800000000000000000) := by
  refine ⟨disjoint_union_left.mpr ⟨FlatZeroForbiddenArea.excluded kept adm,excluded kept adm⟩,?_⟩
  rw [measure_union disjoint_patterns FlatFiveArea.measurable_region,FlatZeroCycleArea.volume_region,
    FlatFiveArea.volume_region,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

#print axioms excluded
#print axioms combined
end
end FlatFiveForbiddenArea

