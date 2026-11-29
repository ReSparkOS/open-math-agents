import IntegerHeightSlice
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Haar averaging for offsets of a fixed slope on the finite product of unit
planar tori used by the deterministic integer transfer. -/
namespace HaarOffsetCount

open MeasureTheory IntegerHeightSlice
open scoped ENNReal

noncomputable section

private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private local instance :
    (volume : Measure (UnitAddCircle × UnitAddCircle)).IsAddLeftInvariant := by
  change ((volume : Measure UnitAddCircle).prod volume).IsAddLeftInvariant
  infer_instance

/-- Product volume is the normalized translation-invariant measure on this torus. -/
theorem translation_preserving {k : ℕ} (v : Torus k) :
    MeasurePreserving (fun o : Torus k => v + o) :=
  volume_preserving_pi (fun i : Fin k => measurePreserving_add_left volume (v i))

def visits {k : ℕ} (N : ℕ) (U : Set (Torus k)) (o s : Torus k) : Finset ℕ := by
  classical exact (Finset.Ico 1 (N+1)).filter (fun j => affine o s j ∈ U)

private theorem exists_max_offset {k : ℕ} (N : ℕ) (U : Set (Torus k)) (s : Torus k) :
    ∃ o : Torus k, ∀ t, (visits N U t s).card ≤ (visits N U o s).card := by
  classical
  let V := (Finset.range (N+1)).filter (fun n => ∃ t, (visits N U t s).card = n)
  have mem (t : Torus k) : (visits N U t s).card ∈ V := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, t, rfl⟩
    have b := Finset.card_filter_le (s := Finset.Ico 1 (N+1))
      (p := fun j => affine t s j ∈ U)
    change (visits N U t s).card ≤ _ at b
    simpa using Nat.lt_succ_of_le b
  have ne : V.Nonempty := ⟨_,mem 0⟩
  obtain ⟨o, ho⟩ := (Finset.mem_filter.mp (V.max'_mem ne)).2
  exact ⟨o, fun t => ho ▸ V.le_max' _ (mem t)⟩

/-- Averaging all translates gives one actual offset with at least the mean
number of visits, for every measurable set and every slope, including zero. -/
theorem exists_offset {k : ℕ} (N : ℕ) {U : Set (Torus k)} (hU : MeasurableSet U)
    (s : Torus k) :
    ∃ o : Torus k, (N : ℝ) * volume.real U ≤ ((visits N U o s).card : ℝ) := by
  classical
  obtain ⟨o,ho⟩ := exists_max_offset N U s
  refine ⟨o,?_⟩
  let f := U.indicator (1 : Torus k → ℝ≥0∞)
  have fm : Measurable f := measurable_one.indicator hU
  have one_shift (j : ℕ) :
      (∫⁻ t : Torus k, f (j • s + t)) = volume U := by
    exact ((translation_preserving (j • s)).lintegral_comp fm).trans
      (lintegral_indicator_one hU)
  have pt (t : Torus k) : ∑ j ∈ Finset.Ico 1 (N+1), f (j • s + t) ≤
      ((visits N U o s).card : ℝ≥0∞) := by
    have b : ((visits N U t s).card : ℝ≥0∞) ≤ (visits N U o s).card := by
      exact_mod_cast ho t
    have eqsum : (∑ j ∈ Finset.Ico 1 (N+1), f (j • s + t)) =
        ∑ j ∈ Finset.Ico 1 (N+1), f (affine t s j) :=
      Finset.sum_congr rfl (fun j _ => congrArg f (add_comm (j • s) t))
    rw [eqsum]
    simpa [f, Set.indicator, Pi.one_apply, Finset.sum_boole, visits] using b
  have integ := lintegral_mono (μ := (volume : Measure (Torus k))) pt
  rw [lintegral_finsetSum (f := fun (j : ℕ) (t : Torus k) => f (j • s + t))
    (Finset.Ico 1 (N+1)) (fun j _ => fm.comp (translation_preserving (j • s)).measurable)] at integ
  simp_rw [one_shift] at integ
  have h : (N : ℝ≥0∞) * volume U ≤ (visits N U o s).card := by
    simpa [nsmul_eq_mul] using integ
  have ans := ENNReal.toReal_mono (by finiteness) h
  simpa [ENNReal.toReal_mul, measureReal_def] using ans

theorem measurable_representative : Measurable representative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem measurable_actual_coordinate {k : ℕ} (i : Fin k) :
    Measurable (fun t : Torus k => actual t i) :=
  (measurable_representative.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
    (measurable_representative.comp (measurable_snd.comp (measurable_pi_apply i)))

theorem measurable_slice {k : ℕ} {T : RefinedRowGeometry.Pt → Prop}
    {h : RefinedRowGeometry.Pt → ℝ} (hT : MeasurableSet {p | T p}) (hh : Measurable h)
    (lower width : ℝ) : MeasurableSet {t : Torus k | slice T h lower width t} := by
  have ht : Measurable (total (k := k) h) :=
    Finset.measurable_fun_sum _ (fun i _ => hh.comp (measurable_actual_coordinate i))
  have hs : MeasurableSet {t : Torus k | ∀ i, T (actual t i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurable_actual_coordinate i) hT)
  exact hs.inter ((measurableSet_le measurable_const ht).inter (measurableSet_lt ht measurable_const))

/-- The deterministic avoidance condition and the actual area of a measurable
height slice together give a lower bound on Mathlib's integer Roth number. -/
theorem measure_times_N_le_roth {k N : ℕ} {T : RefinedRowGeometry.Pt → Prop}
    {h : RefinedRowGeometry.Pt → ℝ} {lower width : ℝ} {s : Torus k}
    (hT : MeasurableSet {p | T p}) (hh : Measurable h)
    (gain : ∀ x y z, T x → T y → T z → RefinedRowGeometry.ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x + h z - 2 * h y)
    (safe : avoids N width s) :
    (N : ℝ) * volume.real {t : Torus k | slice T h lower width t} ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨o,ho⟩ := exists_offset N (measurable_slice hT hh lower width) s
  apply ho.trans
  exact_mod_cast (pullback_card_le_roth (lower := lower) (o := o) gain safe)

#print axioms exists_offset
#print axioms measurable_slice
#print axioms measure_times_N_le_roth

end
end HaarOffsetCount
