import JointCornerHull
import JointCornerMass
import JointCornerCoefficient

/-! The jointly retuned ridge with three extra physical lifts gives actual
ordinary integer sets in [1,N] at every sufficiently large N. -/
namespace JointCornerHeadline
open Set MeasureTheory Real Filter
open JointCornerFrame
open JointCornerMass (oldWitness newWitness)
open JointCornerBase (params)
open RefinedRowGeometry (Pt unitOpen ModRow lift)
open RefinedTileHeight (basePoint)
noncomputable section

private theorem tri_raw {w : Pt} (h : Triangle w) : JointCornerCells.Tri w := by
  refine ⟨h.2.1,h.2.2.1,?_,?_⟩
  · have hv := h.2.2.2.1
    dsimp [JointCornerCells.A,JointCornerCells.η,JointCornerFrame.A,JointCornerFrame.η,JointCornerFrame.level] at *
    linarith only [hv]
  · have hc := h.2.2.2.2
    dsimp [JointCornerCells.A,JointCornerCells.cap,JointCornerCells.v,JointCornerFrame.A,JointCornerFrame.cap,JointCornerFrame.level] at *
    linarith only [hc]

private theorem old_old {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Old z)
    (r : ModRow x y z) : False := by
  obtain ⟨w,i,j,hw,_,rfl⟩ := hy
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1)
    (params.tile_unit z hz.1) hw r
  obtain ⟨ix,hix⟩ := JointCornerGeometry.old_covered hx
  obtain ⟨iz,hiz⟩ := JointCornerGeometry.old_covered hz
  exact JointCornerCells.no_old_sum hix hiz (tri_raw hw) kc lc rx ry

private theorem mixed {x y z : Pt} (hx : Old x) (hy : Patch y) (hz : Patch z)
    (r : ModRow x y z) : 2*level (basePoint y) ≤ level (basePoint z) := by
  have uz := patch_unit hz
  obtain ⟨m,i,j,hm,mt,rfl⟩ := hy
  obtain ⟨e,s,t,he,et,rfl⟩ := hz
  obtain ⟨k,l,kc,lc,rx,ry⟩ := carries (params.tile_unit x hx.1) uz hm r
  obtain ⟨ix,hix⟩ := JointCornerGeometry.old_covered hx
  have ids : s=0 ∨ s=1 := by have b := (tag_bounds et).1; omega
  have idt : t=0 ∨ t=1 := by have b := (tag_bounds et).2.1; omega
  have out := JointCornerCells.mixed_gain hix (tri_raw he) (tri_raw hm) ids idt
    kc lc (tag_bounds et).2.2 rx ry
  rw [base_lift hm mt,base_lift he et]
  dsimp [JointCornerCells.v,JointCornerCells.A] at out
  dsimp [level,A]; linarith only [out]

def geometry : TopPatchTransfer.Geometry (fun p => p∈oldWitness) (fun p => p∈newWitness) η where
  base := basePoint
  v := fun p => level (basePoint p)
  measurable_base := TopPatchTransfer.measurable_basePoint
  measurable_v := by
    have h : Measurable level := by unfold level; fun_prop
    exact h.comp TopPatchTransfer.measurable_basePoint
  measurable_old := JointCornerMass.measurable_old
  measurable_patch := JointCornerMass.measurable_new
  disjoint := fun _ hp ho => (Set.disjoint_left.mp JointCornerMass.old_new ho hp)
  old_unit := fun p hp => params.tile_unit p (JointCornerMass.old_mem hp).1
  patch_unit := fun _ hp => JointCornerFrame.patch_unit (patch_of_raw (JointCornerMass.new_mem hp))
  base_unit := fun _ hp => (patch_base (patch_of_raw (JointCornerMass.new_mem hp))).1
  level_bounds := by
    intro p hp
    have h := patch_base (patch_of_raw (JointCornerMass.new_mem hp))
    exact ⟨h.2.2.2.1.le,by have x := h.2.1; have y := h.2.2.1; dsimp [level,A,D] at *; linarith only [x,y]⟩
  positive := by norm_num [η]
  old_old := fun _ _ _ hx hy hz => old_old (JointCornerMass.old_mem hx)
    (patch_of_raw (JointCornerMass.new_mem hy)) (JointCornerMass.old_mem hz)
  mixed := fun _ _ _ hx hy hz => mixed (JointCornerMass.old_mem hx)
    (patch_of_raw (JointCornerMass.new_mem hy)) (patch_of_raw (JointCornerMass.new_mem hz))
  all_new := fun _ _ _ hx hy hz => JointCornerFrame.all_new (patch_of_raw (JointCornerMass.new_mem hx))
    (patch_of_raw (JointCornerMass.new_mem hy)) (patch_of_raw (JointCornerMass.new_mem hz))

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6463336594379143*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) := by
  obtain ⟨_,h,B,mh,bh,gh⟩ := params.admissible_scorePatch
  let θ := JointCornerMass.areaFloor
  have θp : 0<θ := by norm_num [θ,JointCornerMass.areaFloor]
  have θl : θ<1 := by norm_num [θ,JointCornerMass.areaFloor]
  have box : JointCornerMass.witness ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
    intro p hp
    have u : unitOpen p := hp.elim (geometry.old_unit p) (geometry.patch_unit p)
    exact ⟨⟨u.1.le,u.2.2.1.le⟩,⟨u.2.1.le,u.2.2.2.le⟩⟩
  have fin : volume JointCornerMass.witness < ⊤ := (measure_mono box).trans_lt isCompact_Icc.measure_lt_top
  have area := ENNReal.toReal_mono fin.ne JointCornerMass.total_mass
  rw [ENNReal.toReal_ofReal θp.le] at area
  have hθ : θ ≤ volume.real {p : Pt | p ∈ oldWitness ∨ p ∈ newWitness} := area
  let c := SevenCoefficient.coefficient θ
  let b := JointCornerCoefficient.bound
  have gain : c<b := JointCornerCoefficient.coefficient_lt
  have out := TopPatchTransfer.transfer geometry mh
    (fun p hp => bh p (JointCornerMass.old_mem hp).1)
    (fun x y z hx hy hz => gh x y z (JointCornerMass.old_mem hx).1
        (JointCornerMass.old_mem hy).1 (JointCornerMass.old_mem hz).1)
    θp θl hθ (b-c) (sub_pos.mpr gain)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(b-c))*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) at out
  rw [show c+(b-c)=b by ring] at out
  exact out

theorem explicit_sets : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, x<N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6463336594379143*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_integer_lower_bound] with N h
  obtain ⟨S,hr,hc,hfree⟩ := addRothNumber_spec (Finset.range N)
  refine ⟨S,fun x hx => Finset.mem_range.mp (hr hx),?_,?_⟩
  · intro a ha b hb z hz he
    have ab : a=b := hfree ha hb hz (by simpa only [two_mul] using he)
    exact ⟨ab,by omega⟩
  · rwa [hc, ← rothNumberNat_def]

theorem explicit_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6463336594379143*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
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
    (N:ℝ)*(2:ℝ)^(-2.6463336594379143*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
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

#print axioms explicit_integer_sets_one_to_N
#print axioms geometry
#print axioms explicit_integer_lower_bound
end
end JointCornerHeadline

