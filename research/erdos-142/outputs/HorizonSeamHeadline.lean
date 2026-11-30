import HorizonSeamOldSum
import HorizonSeamReturn
import HorizonSeamMass
import HorizonSeamCoefficient
import HorizonCornerHeadline
import IteratedConvexPatch

/-! A retuned inner tile and a convex perspective height give the integer lower bound. -/
namespace HorizonSeamHeadline
open Set Real MeasureTheory Filter
open RefinedRowGeometry (Pt unitOpen)
open RefinedTileHeight (basePoint)
open HorizonSeamMass (oldWitness newWitness)
noncomputable section

private theorem in_patch {p : Pt} (hp : p∈newWitness) : HorizonSeamFrame.Patch p :=
  HorizonSeamMass.new_mem hp

private theorem in_old {p : Pt} (hp : p∈oldWitness) : HorizonSeamFrame.Old p :=
  HorizonSeamMass.old_mem hp

def geometry : ConvexPatchTransfer.Geometry (fun p => p∈oldWitness)
    (fun p => p∈newWitness) HorizonSeamFrame.levelFloor where
  base := basePoint
  v := fun p => HorizonSeamFrame.level (basePoint p)
  measurable_base := TopPatchTransfer.measurable_basePoint
  measurable_v := HorizonSeamFrame.measurable_level.comp TopPatchTransfer.measurable_basePoint
  measurable_old := HorizonSeamMass.measurable_old
  measurable_patch := HorizonSeamMass.measurable_new
  disjoint := fun _ hn ho => HorizonSeamFrame.old_new (in_patch hn) (in_old ho)
  old_unit := fun _ hp => HorizonSeamFrame.old_unit (in_old hp)
  patch_unit := fun _ hp => HorizonSeamFrame.patch_unit (in_patch hp)
  base_unit := fun _ hp => HorizonSeamFrame.base_unit (HorizonSeamFrame.patch_base (in_patch hp))
  level_bounds := fun _ hp => HorizonSeamFrame.level_bounds (in_patch hp)
  positive := HorizonSeamFrame.floor_pos
  old_old := fun _ _ _ hx hy hz => HorizonSeamOldSum.no_old_sum (in_old hx) (in_patch hy) (in_old hz)
  mixed := fun _ _ _ hx hy hz => HorizonSeamFrame.mixed_gain (in_old hx) (in_patch hy) (in_patch hz)
  all_new := fun _ _ _ hx hy hz => HorizonSeamFrame.all_new (in_patch hx) (in_patch hy) (in_patch hz)

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6400629450354889*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) := by
  obtain ⟨_,h,B,mh,bh,gh⟩ := HorizonCornerBase.params.admissible_scorePatch
  let θ := HorizonSeamMass.areaFloor
  have θp : 0<θ := by norm_num [θ,HorizonSeamMass.areaFloor]
  have θl : θ<1 := by norm_num [θ,HorizonSeamMass.areaFloor]
  have box : HorizonSeamMass.witness ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
    intro p hp
    have u : unitOpen p := hp.elim (geometry.old_unit p) (geometry.patch_unit p)
    exact ⟨⟨u.1.le,u.2.2.1.le⟩,⟨u.2.1.le,u.2.2.2.le⟩⟩
  have finite : volume HorizonSeamMass.witness < ⊤ :=
    (measure_mono box).trans_lt isCompact_Icc.measure_lt_top
  have sep : Disjoint oldWitness newWitness := by
    apply Set.disjoint_left.mpr
    intro p ho hn
    exact geometry.disjoint p hn ho
  have mass := ENNReal.toReal_mono finite.ne (HorizonSeamMass.total_mass sep)
  rw [ENNReal.toReal_ofReal θp.le] at mass
  have hθ : θ ≤ volume.real {p : Pt | p∈oldWitness ∨ p∈newWitness} := mass
  let c := SevenCoefficient.coefficient θ
  let b := HorizonSeamCoefficient.bound
  have gain : c<b := HorizonSeamCoefficient.coefficient_lt
  have out := IteratedConvexPatch.transfer HorizonCornerHeadline.geometry geometry
    (fun p hp => (in_old hp).1) mh
    (fun p hp => bh p (HorizonCornerMass.old_mem hp).1)
    (fun x y z hx hy hz => gh x y z (HorizonCornerMass.old_mem hx).1
      (HorizonCornerMass.old_mem hy).1 (HorizonCornerMass.old_mem hz).1)
    θp θl hθ (b-c) (sub_pos.mpr gain)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(b-c))*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) at out
  rw [show c+(b-c)=b by ring] at out
  exact out

theorem explicit_sets : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, x<N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6400629450354889*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_integer_lower_bound] with N h
  obtain ⟨S,hr,hc,hfree⟩ := addRothNumber_spec (Finset.range N)
  refine ⟨S,fun x hx => Finset.mem_range.mp (hr hx),?_,?_⟩
  · intro a ha b hb z hz he
    have ab : a=b := hfree ha hb hz (by simpa only [two_mul] using he)
    exact ⟨ab,by omega⟩
  · rwa [hc, ← rothNumberNat_def]

theorem explicit_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6400629450354889*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_sets] with N h
  obtain ⟨S,hr,hfree,hcard⟩ := h
  let next : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  refine ⟨S.map next,?_,?_,by simpa using hcard⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨Nat.succ_pos _,hr _ ht⟩
  · intro a ha b hb z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    change x.succ+w.succ = 2*y.succ at he
    obtain ⟨xy,yw⟩ := hfree x hx y hy w hw (by omega)
    exact ⟨congrArg next xy,congrArg next yw⟩

theorem explicit_integer_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℤ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N:ℤ)) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6400629450354889*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_sets_one_to_N] with N h
  obtain ⟨S,hr,hfree,hcard⟩ := h
  let incl : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  refine ⟨S.map incl,?_,?_,by simpa using hcard⟩
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hk
    change (1:ℤ) ≤ (x:ℤ) ∧ (x:ℤ) ≤ N
    exact_mod_cast hr x hx
  · intro a ha b hb z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    change (x:ℤ)+(w:ℤ)=2*(y:ℤ) at he
    have row : x+w=2*y := by exact_mod_cast he
    obtain ⟨xy,yw⟩ := hfree x hx y hy w hw row
    exact ⟨congrArg incl xy,congrArg incl yw⟩

#print axioms geometry
#print axioms explicit_integer_lower_bound
#print axioms explicit_integer_sets_one_to_N
end
end HorizonSeamHeadline
