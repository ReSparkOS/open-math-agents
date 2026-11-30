import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Deleting either endpoint of every reflected pair costs at least the
area of the lower endpoints, even if deletions use both old polygons. -/
namespace ShoulderPairCover
open Set MeasureTheory
noncomputable section

/-- The lower and upper regions need not be measurable. The two sets
whose measures are compared are the measurable overlap and the deletion. -/
theorem involution_cover {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (pres : MeasurePreserving f μ μ) (inv : Function.Involutive f)
    {D U J K : Set α} (apart : Disjoint D U) (low : J ⊆ D)
    (up : MapsTo f J U) (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (cover : ∀ p ∈ J, p ∈ K ∨ f p ∈ K) : μ J ≤ μ K := by
  let B := f ⁻¹' (J \ K)
  have hB : MeasurableSet B := pres.measurable (hJ.diff hK)
  have massB : μ B = μ (J \ K) := pres.measure_preimage (hJ.diff hK).nullMeasurableSet
  have sep : Disjoint (J ∩ K) B := by
    apply Set.disjoint_left.mpr
    intro p hp hb
    change f p ∈ J \ K at hb
    have h : f (f p) ∈ U := up hb.1
    exact Set.disjoint_left.mp apart (low hp.1) (inv p ▸ h)
  have covered : (J ∩ K) ∪ B ⊆ K := by
    rintro p (hp | hb)
    · exact hp.2
    · change f p ∈ J \ K at hb
      have h := (cover (f p) hb.1).resolve_left hb.2
      rwa [inv p] at h
  have split : J = (J ∩ K) ∪ (J \ K) := by
    ext p
    simp only [mem_union,mem_inter_iff,mem_sdiff]
    tauto
  calc
    μ J = μ ((J ∩ K) ∪ (J \ K)) := congrArg μ split
    _ ≤ μ (J ∩ K) + μ (J \ K) := measure_union_le _ _
    _ = μ ((J ∩ K) ∪ B) := by rw [measure_union sep hB,massB]
    _ ≤ μ K := measure_mono covered

abbrev Pt := ℝ × ℝ

theorem reflect_preserving (w : Pt) :
    MeasurePreserving (fun p : Pt => w-p) volume volume := by
  exact ((volume : Measure ℝ).measurePreserving_sub_left w.1).prod
    ((volume : Measure ℝ).measurePreserving_sub_left w.2)

/-- For a fixed lifted midpoint with base w, the unwrapped partner of the
lower point p is w-p. All costs here use ordinary planar Lebesgue measure. -/
theorem planar_cover {w : Pt} {D U J K : Set Pt}
    (apart : Disjoint D U) (low : J ⊆ D) (up : ∀ p ∈ J, w-p ∈ U)
    (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (cover : ∀ p ∈ J, p ∈ K ∨ w-p ∈ K) : volume J ≤ volume K :=
  involution_cover (reflect_preserving w) (fun p => sub_sub_cancel w p)
    apart low (fun _ hp => up _ hp) hJ hK cover

theorem planar_cover_real {w : Pt} {D U J K : Set Pt}
    (apart : Disjoint D U) (low : J ⊆ D) (up : ∀ p ∈ J, w-p ∈ U)
    (hJ : MeasurableSet J) (hK : MeasurableSet K) (finite : volume K ≠ ⊤)
    (cover : ∀ p ∈ J, p ∈ K ∨ w-p ∈ K) : volume.real J ≤ volume.real K :=
  ENNReal.toReal_mono finite (planar_cover apart low up hJ hK cover)

/-- For this one fixed base, deleting J itself attains the covering cost. -/
theorem planar_exact {w : Pt} {D U J : Set Pt}
    (apart : Disjoint D U) (low : J ⊆ D) (up : ∀ p ∈ J, w-p ∈ U)
    (hJ : MeasurableSet J) :
    IsLeast {m | ∃ K : Set Pt, MeasurableSet K ∧
      (∀ p ∈ J, p ∈ K ∨ w-p ∈ K) ∧ volume K = m} (volume J) := by
  constructor
  · exact ⟨J,hJ,fun _ hp => Or.inl hp,rfl⟩
  · rintro m ⟨K,hK,cover,rfl⟩
    exact planar_cover apart low up hJ hK cover

#print axioms involution_cover
#print axioms reflect_preserving
#print axioms planar_cover
#print axioms planar_cover_real
#print axioms planar_exact
end
end ShoulderPairCover
