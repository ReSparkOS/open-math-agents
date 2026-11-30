import CappedCornerHull
import CappedCornerMass
import CappedCornerCoefficient

/-! The retained ridge and three capped lifts supply ordinary integer sets. -/
namespace CappedCornerHeadline
open Set MeasureTheory Real Filter
open CappedCornerFrame
open CappedCornerMass (oldWitness newWitness)
open RetunedRidgeBase (params)
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint)
noncomputable section

private theorem tri_raw {w : Pt} (h : Triangle w) : CappedCornerCells.Tri w := by
  refine ⟨h.2.1,h.2.2.1,?_,?_⟩
  · have hv := h.2.2.2.1
    dsimp [CappedCornerCells.A,CappedCornerCells.η,CappedCornerFrame.A,CappedCornerFrame.η,CappedCornerFrame.level] at *
    linarith only [hv]
  · have hc := h.2.2.2.2
    dsimp [CappedCornerCells.A,CappedCornerCells.cap,CappedCornerCells.v,CappedCornerFrame.A,CappedCornerFrame.cap,CappedCornerFrame.level] at *
    linarith only [hc]

private theorem old_old {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Old z)
    (r : ModRow x y z) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hy
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1)
    (params.tile_unit z hz.1) hw r
  obtain ⟨ix,hix⟩ := CappedCornerGeometry.old_covered hx
  obtain ⟨iz,hiz⟩ := CappedCornerGeometry.old_covered hz
  exact CappedCornerCells.no_old_sum hix hiz (tri_raw hw) kc lc rx ry

private theorem mixed {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) : 2*level (basePoint y) ≤ level (basePoint z) := by
  have uz := patch_unit hz
  obtain ⟨m,i,j,hm,mt,rfl⟩ := hy
  obtain ⟨e,s,t,he,et,rfl⟩ := hz
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1) uz hm r
  obtain ⟨ix,hix⟩ := CappedCornerGeometry.old_covered hx
  have ids : s=0 ∨ s=1 := by have b := (tag_bounds et).1; omega
  have idt : t=0 ∨ t=1 := by have b := (tag_bounds et).2.1; omega
  have out := CappedCornerCells.mixed_gain hix (tri_raw he) (tri_raw hm) ids idt
    kc lc (tag_bounds et).2.2 rx ry
  rw [base_lift hm mt,base_lift he et]
  dsimp [CappedCornerCells.v,CappedCornerCells.A] at out
  dsimp [level,A]; linarith only [out]

def geometry : TopPatchTransfer.Geometry (fun p => p∈oldWitness) (fun p => p∈newWitness) η where
  base := basePoint
  v := fun p => level (basePoint p)
  measurable_base := TopPatchTransfer.measurable_basePoint
  measurable_v := by
    have h : Measurable level := by unfold level; fun_prop
    exact h.comp TopPatchTransfer.measurable_basePoint
  measurable_old := CappedCornerMass.measurable_old
  measurable_patch := CappedCornerMass.measurable_new
  disjoint := fun _ hp ho => (Set.disjoint_left.mp CappedCornerMass.old_new ho hp)
  old_unit := fun p hp => params.tile_unit p (CappedCornerMass.old_mem hp).1
  patch_unit := fun _ hp => CappedCornerFrame.patch_unit (patch_of_raw (CappedCornerMass.new_mem hp))
  base_unit := fun _ hp => (patch_base (patch_of_raw (CappedCornerMass.new_mem hp))).1
  level_bounds := by
    intro p hp
    have h := patch_base (patch_of_raw (CappedCornerMass.new_mem hp))
    exact ⟨h.2.2.2.1.le,by have x := h.2.1; have y := h.2.2.1; dsimp [level,A,D] at *; linarith only [x,y]⟩
  positive := by norm_num [η]
  old_old := fun _ _ _ hx hy hz => old_old (CappedCornerMass.old_mem hx)
    (patch_of_raw (CappedCornerMass.new_mem hy)) (CappedCornerMass.old_mem hz)
  mixed := fun _ _ _ hx hy hz => mixed (CappedCornerMass.old_mem hx)
    (patch_of_raw (CappedCornerMass.new_mem hy)) (patch_of_raw (CappedCornerMass.new_mem hz))
  all_new := fun _ _ _ hx hy hz => CappedCornerFrame.all_new (patch_of_raw (CappedCornerMass.new_mem hx))
    (patch_of_raw (CappedCornerMass.new_mem hy)) (patch_of_raw (CappedCornerMass.new_mem hz))

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6463513257172205*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) := by
  obtain ⟨_,h,B,mh,bh,gh⟩ := params.admissible_scorePatch
  let θ := CappedCornerMass.areaFloor
  have θp : 0<θ := by norm_num [θ,CappedCornerMass.areaFloor]
  have θl : θ<1 := by norm_num [θ,CappedCornerMass.areaFloor]
  have box : CappedCornerMass.witness ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
    intro p hp
    have u : unitOpen p := hp.elim (geometry.old_unit p) (geometry.patch_unit p)
    exact ⟨⟨u.1.le,u.2.2.1.le⟩,⟨u.2.1.le,u.2.2.2.le⟩⟩
  have fin : volume CappedCornerMass.witness < ⊤ := (measure_mono box).trans_lt isCompact_Icc.measure_lt_top
  have area := ENNReal.toReal_mono fin.ne CappedCornerMass.total_mass
  rw [ENNReal.toReal_ofReal θp.le] at area
  have hθ : θ ≤ volume.real {p : Pt | p ∈ oldWitness ∨ p ∈ newWitness} := area
  let c := SevenCoefficient.coefficient θ
  let b := CappedCornerCoefficient.bound
  have gain : c<b := CappedCornerCoefficient.coefficient_lt
  have out := TopPatchTransfer.transfer geometry mh
    (fun p hp => bh p (CappedCornerMass.old_mem hp).1)
    (fun x y z hx hy hz => gh x y z (CappedCornerMass.old_mem hx).1
        (CappedCornerMass.old_mem hy).1 (CappedCornerMass.old_mem hz).1)
    θp θl hθ (b-c) (sub_pos.mpr gain)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(b-c))*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) at out
  rw [show c+(b-c)=b by ring] at out
  exact out

#print axioms geometry
#print axioms explicit_integer_lower_bound
end
end CappedCornerHeadline

