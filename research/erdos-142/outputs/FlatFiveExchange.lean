import FlatFiveArea
import FlatFiveRegion
import FlatCornerTile
import Mathlib.MeasureTheory.Group.Prod

/-! A local exchange bound for arbitrary changes to the flat tile. -/
namespace FlatFiveExchange
open FlatCornerGeometry FlatCornerTile OrderedHeightRows Set MeasureTheory
open FlatZeroCycleRegion (hor)
noncomputable section

/-- An added point has at least one absent partner in a disjoint family of
windows. The maps into the windows preserve measure. The added set itself
need not be measurable. -/
theorem window_cover {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α}
    {A S : Set α} {W : ι → Set α} {f : ι → α → α}
    (pres : ∀ i, MeasurePreserving (f i) μ μ)
    (sep : ∀ i j, i≠j → Disjoint (W i) (W j)) (hm : ∀ i, MeasurableSet (W i))
    (hS : MeasurableSet S) (hit : ∀ p∈A, ∃ i, f i p∈W i ∧ f i p∉S) :
    μ A ≤ μ ((⋃ i, W i) \ S) := by
  let D := fun i => W i \ S
  have ds (i j : ι) (ij : i≠j) : Disjoint (D i) (D j) :=
    (sep i j ij).mono sdiff_subset sdiff_subset
  have dm (i : ι) : MeasurableSet (D i) := (hm i).diff hS
  have sub : A ⊆ ⋃ i, f i ⁻¹' D i := by
    intro p hp
    obtain ⟨i,wi,si⟩ := hit p hp
    exact mem_iUnion.mpr ⟨i,wi,si⟩
  have decomp : (⋃ i, D i) = (⋃ i, W i) \ S := by
    ext p
    simp only [mem_iUnion,mem_sdiff,D]
    grind
  calc
    μ A ≤ μ (⋃ i, f i ⁻¹' D i) := measure_mono sub
    _ ≤ ∑' i, μ (f i ⁻¹' D i) := measure_iUnion_le _
    _ = ∑' i, μ (D i) := tsum_congr (fun i => (pres i).measure_preimage (dm i).nullMeasurableSet)
    _ = μ (⋃ i, D i) := (measure_iUnion (fun i j ij => ds i j ij) dm).symm
    _ = _ := congrArg μ decomp

abbrev B := FlatFiveArea.region
def baseline : Set Pt := {p | tile scorePatch p}
def offset (i : Fin 3) : ℝ := ((i.val:ℝ)+1)/5
def translate (d : ℝ) (p : Pt) := hor p d
def window (i : Fin 3) : Set Pt := translate (-offset i) ⁻¹' B
def partnerWindows : Set Pt := ⋃ i, window i
def fourWindows : Set Pt := B ∪ partnerWindows

private theorem translation_preserving (d : ℝ) :
    MeasurePreserving (translate d) (volume : Measure Pt) volume := by
  exact ((measurePreserving_add_right (volume : Measure ℝ) d).prod (MeasurePreserving.id _))

private theorem back (i : Fin 3) (p : Pt) :
    translate (-offset i) (translate (offset i) p)=p := by
  ext <;> simp [translate,hor]

private theorem forth (i : Fin 3) (p : Pt) :
    translate (offset i) (translate (-offset i) p)=p := by
  ext <;> simp [translate,hor]

theorem measurable_window (i : Fin 3) : MeasurableSet (window i) :=
  (translation_preserving _).measurable FlatFiveArea.measurable_region

theorem volume_window (i : Fin 3) : volume (window i)=volume B :=
  (translation_preserving _).measure_preimage FlatFiveArea.measurable_region.nullMeasurableSet

private theorem horizontal_bound {p : Pt} (h : p∈B) : 3/10<p.1 ∧ p.1<2/5 := by
  obtain ⟨a,b,_,_,_⟩ := h
  exact ⟨by linarith,by linarith⟩

theorem separated (i j : Fin 3) (h : i≠j) : Disjoint (window i) (window j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  have a := horizontal_bound hi
  have b := horizontal_bound hj
  change (3/10<p.1 + -offset i ∧ p.1 + -offset i<2/5) at a
  change (3/10<p.1 + -offset j ∧ p.1 + -offset j<2/5) at b
  fin_cases i <;> fin_cases j <;> first | exact h rfl | (norm_num [offset] at a b; linarith)

theorem volume_partners : volume partnerWindows=3*volume B := by
  unfold partnerWindows
  rw [measure_iUnion (fun i j ij => separated i j ij) measurable_window,tsum_fintype]
  simp [volume_window]

theorem occupied_partners : partnerWindows ⊆ baseline := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  let q := translate (-offset i) p
  have hq : q∈B := hi
  let a := 1-2*q.1
  let n := 2*q.1+2*q.2-17/12
  have candidate : FlatFiveRegion.candidate a n := hq
  have rep : lift (FlatZeroCycleRegion.base a n) 0 0=q := by
    ext <;> simp [FlatZeroCycleRegion.base,a,n,lift,RefinedRowGeometry.lift]; ring
  have partners := FlatFiveRegion.partners candidate
  obtain ⟨_,p₁,p₂,tag,eqn⟩ := partners
  rw [rep] at p₁ p₂ eqn
  have third : tile scorePatch (hor q (3/5)) := Or.inr ⟨_,1,0,tag,eqn⟩
  have p₁' : tile scorePatch (hor q (1/5)) := Or.inl p₁
  have p₂' : tile scorePatch (hor q (2/5)) := Or.inl p₂
  have eq : translate (offset i) q=p := forth i p
  change tile scorePatch p
  rw [←eq]
  fin_cases i
  · convert p₁' using 2; norm_num [translate,offset]
  · convert p₂' using 2; norm_num [translate,offset]
  · convert third using 2; norm_num [translate,offset]

theorem exchange_local {S : Set Pt} (hS : MeasurableSet S) (adm : ∃ H, pays S H) :
    volume (B ∩ S) ≤ volume (partnerWindows \ S) := by
  apply window_cover (f:=fun i => translate (offset i)) (fun i => translation_preserving _)
    separated measurable_window hS
  rintro p ⟨bp,sp⟩
  have missing : ∃ i : Fin 3, translate (offset i) p ∉ S := by
    by_contra! all
    apply FlatFiveRegion.four_row_contradiction p sp ?_ ?_ ?_ adm
    · simpa [translate,offset] using all 0
    · convert all 1 using 2; norm_num [translate,offset]
    · convert all 2 using 2; norm_num [translate,offset]
  obtain ⟨i,hi⟩ := missing
  refine ⟨i,?_,hi⟩
  change translate (-offset i) (translate (offset i) p)∈B
  rwa [back]

theorem exchange {S : Set Pt} (hS : MeasurableSet S) (adm : ∃ H, pays S H) :
    volume (B ∩ S) ≤ volume (baseline \ S) :=
  (exchange_local hS adm).trans (measure_mono (sdiff_subset_sdiff_left occupied_partners))

theorem local_occupancy {S : Set Pt} (hS : MeasurableSet S) (adm : ∃ H, pays S H) :
    volume (fourWindows ∩ S) ≤ 3*volume B := by
  change volume ((B∪partnerWindows)∩S)≤_
  rw [union_inter_distrib_right]
  calc
    _ ≤ volume (B∩S)+volume (partnerWindows∩S) := measure_union_le _ _
    _ ≤ volume (partnerWindows\S)+volume (partnerWindows∩S) :=
      add_le_add (exchange_local hS adm) le_rfl
    _ = volume partnerWindows := measure_sdiff_add_inter partnerWindows hS
    _ = _ := volume_partners

theorem baseline_exact : volume (fourWindows ∩ baseline)=3*volume B := by
  obtain ⟨hm,H,_,_,_,pay⟩ := FlatCornerTile.admissible_scorePatch
  apply le_antisymm (local_occupancy hm ⟨H,fun x hx y hy z hz row => pay x y z hx hy hz row⟩)
  rw [←volume_partners]
  exact measure_mono (fun p hp => ⟨Or.inr hp,occupied_partners hp⟩)

theorem exact_local_cap : volume (fourWindows ∩ baseline)=
    ENNReal.ofReal (89918748191/5360000000000) := by
  rw [baseline_exact,FlatFiveArea.volume_region]
  rw [show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  norm_num

#print axioms window_cover
#print axioms exchange_local
#print axioms exchange
#print axioms local_occupancy
#print axioms baseline_exact
#print axioms exact_local_cap
end
end FlatFiveExchange
