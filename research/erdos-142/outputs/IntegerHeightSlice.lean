import SevenTileHeight
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Topology.Instances.AddCircle.Real

/-! Deterministic affine transfer from a slice of a product of planar tiles
to a subset of {1,...,N}. The avoidance hypothesis concerns multiples of one
slope in the genuine quotient torus and the projection of an ordinary ball. -/
namespace IntegerHeightSlice

open RefinedRowGeometry
open scoped BigOperators
noncomputable section

abbrev Torus (k : ℕ) := Fin k → UnitAddCircle × UnitAddCircle
abbrev Vectors (k : ℕ) := Fin k → Pt

def representative (t : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 t).val
def actual {k : ℕ} (t : Torus k) : Vectors k := fun i =>
  (representative (t i).1, representative (t i).2)

def project {k : ℕ} (v : Vectors k) : Torus k := fun i =>
  ((v i).1,(v i).2)
def normSq {k : ℕ} (v : Vectors k) : ℝ := ∑ i, ((v i).1^2+(v i).2^2)
def total {k : ℕ} (h : Pt → ℝ) (t : Torus k) : ℝ := ∑ i, h (actual t i)
def slice {k : ℕ} (T : Pt → Prop) (h : Pt → ℝ) (lower width : ℝ) (t : Torus k) : Prop :=
  (∀ i, T (actual t i)) ∧ lower ≤ total h t ∧ total h t < lower+width

/-- The image of the open Euclidean ball whose squared radius is 2*width. -/
def ballImage (k : ℕ) (width : ℝ) : Set (Torus k) :=
  project '' {d | normSq d < 2*width}
def affine {k : ℕ} (offset slope : Torus k) (t : ℕ) : Torus k := offset+t•slope
def avoids {k : ℕ} (N : ℕ) (width : ℝ) (slope : Torus k) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ N → d•slope ∉ ballImage k width
def hits {k : ℕ} (N : ℕ) (T : Pt → Prop) (h : Pt → ℝ) (lower width : ℝ)
    (offset slope : Torus k) : Finset ℕ := by
  classical exact (Finset.Ico 1 (N+1)).filter (fun t => slice T h lower width (affine offset slope t))

private theorem coe_rep (t : UnitAddCircle) : ((representative t : ℝ) : UnitAddCircle)=t :=
  (AddCircle.equivIco 1 0).symm_apply_apply t

private theorem coordinate_carry (x y z : UnitAddCircle) (eqn : x+z=y+y) :
    ∃ n : ℤ, representative x+representative z=2*representative y+n := by
  have h : (((representative x+representative z-(representative y+representative y):ℝ)) :
      UnitAddCircle)=0 := by
    simp only [AddCircle.coe_sub,AddCircle.coe_add,coe_rep,eqn,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,mul_one] at hn
  linarith

theorem actual_midpoint {k : ℕ} {x y z : Torus k} (mid : x+z=y+y) (i : Fin k) :
    ModRow (actual x i) (actual y i) (actual z i) := by
  have hi := congrFun mid i
  obtain ⟨a,ha⟩ := coordinate_carry (x i).1 (y i).1 (z i).1 (congrArg Prod.fst hi)
  obtain ⟨b,hb⟩ := coordinate_carry (x i).2 (y i).2 (z i).2 (congrArg Prod.snd hi)
  exact ⟨a,b,ha,hb⟩

private theorem project_difference {k : ℕ} (x z : Torus k) :
    project (actual z - actual x) = z-x := by
  funext i
  apply Prod.ext <;> change (((representative _-representative _ : ℝ)) : UnitAddCircle)=_
  all_goals rw [AddCircle.coe_sub,coe_rep,coe_rep]; rfl

/-- Every midpoint row in the same half-open height interval has an ordinary
representative chord whose squared norm is strictly below twice the width. -/
theorem short_chord {k : ℕ} {T : Pt → Prop} {h : Pt → ℝ} {lower width : ℝ}
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x+h z-2*h y)
    {x y z : Torus k} (hx : slice T h lower width x) (hy : slice T h lower width y)
    (hz : slice T h lower width z) (mid : x+z=y+y) :
    normSq (actual z-actual x) < 2*width := by
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    gain _ _ _ (hx.1 i) (hy.1 i) (hz.1 i) (actual_midpoint mid i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  have norm_eq : normSq (actual z-actual x) =
      ∑ i, RefinedTileHeight.chord (actual x i) (actual z i) := by
    unfold normSq RefinedTileHeight.chord
    apply Finset.sum_congr rfl
    intro i _
    change ((actual z i).1-(actual x i).1)^2+((actual z i).2-(actual x i).2)^2=_
    ring
  rw [norm_eq]
  change (∑ i, RefinedTileHeight.chord (actual x i) (actual z i)) ≤
    total h x+total h z-2*total h y at summed
  linarith only [summed,hx.2.2,hz.2.2,hy.2.1]

private theorem affine_midpoint {k : ℕ} (o s : Torus k) {a b c : ℕ} (h : a+c=b+b) :
    affine o s a+affine o s c=affine o s b+affine o s b := by
  unfold affine
  calc
    _ = (o+o)+(a+c)•s := by rw [add_nsmul]; abel
    _ = _ := by rw [h,add_nsmul]; abel

private theorem affine_difference {k : ℕ} (o s : Torus k) {a c : ℕ} (h : a≤c) :
    affine o s c-affine o s a=(c-a)•s := by
  have ha : (c-a)•s+a•s=c•s := by rw [← add_nsmul, Nat.sub_add_cancel h]
  unfold affine
  rw [← ha]
  abel

/-- On 1,...,N a nontrivial progression would exhibit the forbidden slope
multiple (larger endpoint minus smaller endpoint) in the projected ball. -/
theorem pullback_threeAPFree {k N : ℕ} {T : Pt → Prop} {h : Pt → ℝ} {lower width : ℝ}
    {o s : Torus k}
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x+h z-2*h y)
    (safe : avoids N width s) :
    ThreeAPFree ((hits N T h lower width o s : Finset ℕ) : Set ℕ) := by
  classical
  apply threeAPFree_iff_eq_right.mpr
  intro a aMem b bMem c cMem mid
  have unpack {t : ℕ} (hm : t ∈ hits N T h lower width o s) :
      (1≤t ∧ t<N+1) ∧ slice T h lower width (affine o s t) := by
    simpa [hits,Finset.mem_filter,Finset.mem_Ico] using hm
  obtain ⟨ia,ha⟩ := unpack aMem
  obtain ⟨_,hb⟩ := unpack bMem
  obtain ⟨ic,hc⟩ := unpack cMem
  have exclude {u v : ℕ} (lt : u<v) (endbound : v<N+1)
      (hu : slice T h lower width (affine o s u))
      (hv : slice T h lower width (affine o s v)) (eqn : u+v=b+b) : False := by
    apply safe (v-u) (by omega) (by omega)
    refine ⟨_, short_chord gain hu hb hv (affine_midpoint o s eqn),?_⟩
    rw [project_difference,affine_difference o s lt.le]
  rcases lt_trichotomy a c with hlt | heq | hgt
  · exact False.elim (exclude hlt ic.2 ha hc mid)
  · exact heq
  · exact False.elim (exclude hgt ia.2 hc ha (by omega))

theorem pullback_card_le_roth {k N : ℕ} {T : Pt → Prop} {h : Pt → ℝ} {lower width : ℝ}
    {o s : Torus k}
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x+h z-2*h y)
    (safe : avoids N width s) :
    (hits N T h lower width o s).card ≤ rothNumberNat N := by
  classical
  have hs := (pullback_threeAPFree (lower:=lower) (o:=o) gain safe).le_addRothNumber
    (Finset.filter_subset (fun t => slice T h lower width (affine o s t)) (Finset.Ico 1 (N+1)))
  rw [addRothNumber_Ico] at hs
  simpa using hs

/-- Concrete invocation on the unconditionally admissible seven-polygon set. -/
theorem seven_polygon_integer_transfer :
    ∃ h : Pt → ℝ, Measurable h ∧ ∀ (k N : ℕ) (lower width : ℝ) (o s : Torus k),
    avoids N width s →
    ThreeAPFree ((hits N SevenTileHeight.tile h lower width o s : Finset ℕ) : Set ℕ) ∧
    (hits N SevenTileHeight.tile h lower width o s).card ≤ rothNumberNat N := by
  obtain ⟨h,_,meas,_,gain⟩ := SevenTileHeight.seven_polygon_admissible.2
  exact ⟨h, meas, fun _ _ _ _ _ _ safe =>
    ⟨pullback_threeAPFree gain safe,pullback_card_le_roth gain safe⟩⟩

#print axioms short_chord
#print axioms pullback_threeAPFree
#print axioms pullback_card_le_roth
#print axioms seven_polygon_integer_transfer
end
end IntegerHeightSlice
