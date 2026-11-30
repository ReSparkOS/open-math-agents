import HorizonCornerHull
import HorizonCornerMass


/-! The jointly retuned ridge with three extra physical lifts gives actual
ordinary integer sets in [1,N] at every sufficiently large N. -/
namespace HorizonCornerHeadline
open Set MeasureTheory Real Filter
open HorizonCornerFrame
open HorizonCornerMass (oldWitness newWitness)
open HorizonCornerBase (params)
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint)
noncomputable section

private theorem tri_raw {w : Pt} (h : Triangle w) : HorizonCornerCells.Tri w := by
  refine ⟨h.2.1,h.2.2.1,?_,?_⟩
  · have hv := h.2.2.2.1
    dsimp [HorizonCornerCells.A,HorizonCornerCells.η,HorizonCornerFrame.A,HorizonCornerFrame.η,HorizonCornerFrame.level] at *
    linarith only [hv]
  · have hc := h.2.2.2.2
    dsimp [HorizonCornerCells.A,HorizonCornerCells.cap,HorizonCornerCells.v,HorizonCornerFrame.A,HorizonCornerFrame.cap,HorizonCornerFrame.level] at *
    linarith only [hc]

private theorem old_old {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Old z)
    (r : ModRow x y z) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hy
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1)
    (params.tile_unit z hz.1) hw r
  obtain ⟨ix,hix⟩ := HorizonCornerGeometry.old_covered hx
  obtain ⟨iz,hiz⟩ := HorizonCornerGeometry.old_covered hz
  exact HorizonCornerCells.no_old_sum hix hiz (tri_raw hw) kc lc rx ry

private theorem mixed {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) : 2*level (basePoint y) ≤ level (basePoint z) := by
  have uz := patch_unit hz
  obtain ⟨m,i,j,hm,mt,rfl⟩ := hy
  obtain ⟨e,s,t,he,et,rfl⟩ := hz
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1) uz hm r
  obtain ⟨ix,hix⟩ := HorizonCornerGeometry.old_covered hx
  have ids : s=0 ∨ s=1 := by have b := (tag_bounds et).1; omega
  have idt : t=0 ∨ t=1 := by have b := (tag_bounds et).2.1; omega
  have out := HorizonCornerCells.mixed_gain hix (tri_raw he) (tri_raw hm) ids idt
    kc lc (tag_bounds et).2.2 rx ry
  rw [base_lift hm mt,base_lift he et]
  dsimp [HorizonCornerCells.v,HorizonCornerCells.A] at out
  dsimp [level,A]; linarith only [out]

def geometry : TopPatchTransfer.Geometry (fun p => p∈oldWitness) (fun p => p∈newWitness) η where
  base := basePoint
  v := fun p => level (basePoint p)
  measurable_base := TopPatchTransfer.measurable_basePoint
  measurable_v := by
    have h : Measurable level := by unfold level; fun_prop
    exact h.comp TopPatchTransfer.measurable_basePoint
  measurable_old := HorizonCornerMass.measurable_old
  measurable_patch := HorizonCornerMass.measurable_new
  disjoint := fun _ hp ho => (Set.disjoint_left.mp HorizonCornerMass.old_new ho hp)
  old_unit := fun p hp => params.tile_unit p (HorizonCornerMass.old_mem hp).1
  patch_unit := fun _ hp => HorizonCornerFrame.patch_unit (patch_of_raw (HorizonCornerMass.new_mem hp))
  base_unit := fun _ hp => (patch_base (patch_of_raw (HorizonCornerMass.new_mem hp))).1
  level_bounds := by
    intro p hp
    have h := patch_base (patch_of_raw (HorizonCornerMass.new_mem hp))
    exact ⟨h.2.2.2.1.le,by have x := h.2.1; have y := h.2.2.1; dsimp [level,A,D] at *; linarith only [x,y]⟩
  positive := by norm_num [η]
  old_old := fun _ _ _ hx hy hz => old_old (HorizonCornerMass.old_mem hx)
    (patch_of_raw (HorizonCornerMass.new_mem hy)) (HorizonCornerMass.old_mem hz)
  mixed := fun _ _ _ hx hy hz => mixed (HorizonCornerMass.old_mem hx)
    (patch_of_raw (HorizonCornerMass.new_mem hy)) (patch_of_raw (HorizonCornerMass.new_mem hz))
  all_new := fun _ _ _ hx hy hz => HorizonCornerFrame.all_new (patch_of_raw (HorizonCornerMass.new_mem hx))
    (patch_of_raw (HorizonCornerMass.new_mem hy)) (patch_of_raw (HorizonCornerMass.new_mem hz))

#print axioms geometry
end
end HorizonCornerHeadline
