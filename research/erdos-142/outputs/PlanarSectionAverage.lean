import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! Haar averaging on translated finite sections of the unit planar torus.
The capacity bound on the 147-element group is an explicit hypothesis. -/
namespace PlanarSectionAverage

open MeasureTheory
open scoped ENNReal

abbrev Plane := UnitAddCircle × UnitAddCircle
abbrev Layers := ZMod 7 × (ZMod 7 × ZMod 3)

/-- Only the strict rows with distinct endpoints are needed. -/
def StrictHeight {G : Type*} [AddCommGroup G] (S : Set G) (h : G → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x ≠ z → 2 * h y < h x + h z

noncomputable def sectionMask {I : Type*} [Fintype I] (e : I → Plane)
    (S : Set Plane) (t : Plane) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => e i + t ∈ S)

/-- Each offset sees at most K hits, so the sum of their Haar areas is at most K. -/
theorem translated_section_average {I : Type*} [Fintype I] (e : I → Plane)
    {S : Set Plane} (meas : MeasurableSet S) {K : ℕ}
    (bound : ∀ t, (sectionMask e S t).card ≤ K) :
    (Fintype.card I : ℝ≥0∞) * volume S ≤ K := by
  classical
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  let _ : (volume : Measure Plane).IsAddLeftInvariant := by
    change ((volume : Measure UnitAddCircle).prod volume).IsAddLeftInvariant
    infer_instance
  let f := S.indicator (1 : Plane → ℝ≥0∞)
  have fm : Measurable f := measurable_one.indicator meas
  have pointwise (t : Plane) : ∑ i : I, f (e i + t) ≤ (K : ℝ≥0∞) := by
    have b : ((sectionMask e S t).card : ℝ≥0∞) ≤ K := by exact_mod_cast bound t
    simpa [f, Set.indicator, Pi.one_apply, Finset.sum_boole, sectionMask] using b
  have integ := lintegral_mono (μ := (volume : Measure Plane)) pointwise
  rw [lintegral_finsetSum (f := fun (i : I) (t : Plane) => f (e i + t))
      Finset.univ (fun i _ => fm.comp (measurable_const_add (e i)))] at integ
  simp_rw [lintegral_add_left_eq_self f,
    show (∫⁻ t, f t) = volume S from lintegral_indicator_one meas] at integ
  simpa [nsmul_eq_mul] using integ

/-- A finite strict-height capacity supplies the section bound for every translate. -/
theorem finite_height_transfer {G : Type*} [AddCommGroup G] [Fintype G]
    (e : G →+ Plane) (inj : Function.Injective e) {K : ℕ}
    (capacity : ∀ (D : Finset G) (g : G → ℝ), StrictHeight (D : Set G) g → D.card ≤ K)
    {S : Set Plane} (meas : MeasurableSet S) {h : Plane → ℝ} (ok : StrictHeight S h) :
    (Fintype.card G : ℝ≥0∞) * volume S ≤ K := by
  classical
  apply translated_section_average e meas
  intro t
  apply capacity (sectionMask e S t) (fun x => h (e x + t))
  intro x hx y hy z hz mid ne
  simp only [sectionMask, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have eqn := congrArg e mid
  simp only [map_add] at eqn
  have mapped : (e x + t) + (e z + t) = (e y + t) + (e y + t) := by
    calc
      _ = (e x + e z) + (t + t) := by abel
      _ = (e y + e y) + (t + t) := by rw [eqn]
      _ = _ := by abel
  exact ok _ hx _ hy _ hz mapped (fun eq => ne (inj (add_right_cancel eq)))

private noncomputable def crt : ZMod 21 ≃+* ZMod 7 × ZMod 3 :=
  ZMod.chineseRemainder (show Nat.Coprime 7 3 by decide)

/-- Horizontal order 7 and vertical order 21, parametrized by the three layers. -/
noncomputable def embed : Layers →+ Plane where
  toFun p := (ZMod.toAddCircle p.1, ZMod.toAddCircle (crt.symm p.2))
  map_zero' := by simp
  map_add' x y := by simp

theorem embed_injective : Function.Injective embed := by
  intro x y eq
  apply Prod.ext
  · exact ZMod.toAddCircle_injective 7 (congrArg Prod.fst eq)
  · exact crt.symm.injective (ZMod.toAddCircle_injective 21 (congrArg Prod.snd eq))

/-- Completed-measurable planar version, conditional only on the displayed finite capacity. -/
theorem planar_area_le_eight_over_twenty_one
    (capacity : ∀ (D : Finset Layers) (g : Layers → ℝ),
      StrictHeight (D : Set Layers) g → D.card ≤ 56)
    {S : Set Plane} (meas : NullMeasurableSet S volume)
    {h : Plane → ℝ} (ok : StrictHeight S h) :
    volume.real S ≤ 8 / 21 := by
  obtain ⟨T, sub, hm, ae⟩ := meas.exists_measurable_subset_ae_eq
  have good : StrictHeight T h :=
    fun x hx y hy z hz mid ne => ok x (sub hx) y (sub hy) z (sub hz) mid ne
  have bound := finite_height_transfer embed embed_injective capacity hm good
  have card : Fintype.card Layers = 147 := by simp [Layers, Fintype.card_prod, ZMod.card]
  rw [card] at bound
  have re := ENNReal.toReal_mono (by finiteness) bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at re
  change (147 : ℝ) * volume.real T ≤ 56 at re
  have ans : volume.real T ≤ 8 / 21 := by linarith
  simpa only [measureReal_def, measure_congr ae] using ans

#print axioms translated_section_average
#print axioms finite_height_transfer
#print axioms planar_area_le_eight_over_twenty_one
end PlanarSectionAverage
