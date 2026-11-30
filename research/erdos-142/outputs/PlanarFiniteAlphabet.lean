import TileHaarMass
import HaarOffsetCount

/-! Extract a modular alphabet from any measurable quantitative planar tile. -/
namespace PlanarFiniteAlphabet
open MeasureTheory Set IntegerHeightSlice RefinedRowGeometry
open scoped ENNReal
noncomputable section

private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private theorem translate_hits {ι : Type*} [Fintype ι] (v : ι → Torus 1)
    {U : Set (Torus 1)} (hU : MeasurableSet U) (b : ℕ)
    (h : (b:ℝ) < Fintype.card ι * volume.real U) :
    ∃ o : Torus 1, ∃ D : Finset ι, b<D.card ∧ ∀ i ∈ D, v i+o ∈ U := by
  classical
  by_contra! bad
  let f := U.indicator (1 : Torus 1 → ℝ≥0∞)
  have fm : Measurable f := measurable_one.indicator hU
  have row (i : ι) : (∫⁻ o : Torus 1, f (v i+o)) = volume U :=
    ((HaarOffsetCount.translation_preserving (v i)).lintegral_comp fm).trans
      (lintegral_indicator_one hU)
  have bound (o : Torus 1) : ∑ i, f (v i+o) ≤ (b:ℝ≥0∞) := by
    let D := Finset.univ.filter (fun i => v i+o ∈ U)
    have dc : D.card ≤ b := by
      by_contra! excess
      obtain ⟨i,hi,hn⟩ := bad o D excess
      exact hn (Finset.mem_filter.mp hi).2
    have cast : (D.card:ℝ≥0∞) ≤ b := by exact_mod_cast dc
    simpa [f,D,Set.indicator,Pi.one_apply,Finset.sum_boole] using cast
  have total := lintegral_mono (μ:=(volume:Measure (Torus 1))) bound
  rw [lintegral_finsetSum (f:=fun (i : ι) (o : Torus 1) => f (v i+o)) Finset.univ (fun i _ =>
    fm.comp (HaarOffsetCount.translation_preserving (v i)).measurable)] at total
  simp_rw [row] at total
  have upper : (Fintype.card ι : ℝ≥0∞)*volume U ≤ b := by
    simpa [nsmul_eq_mul] using total
  have realUpper := ENNReal.toReal_mono (by finiteness) upper
  rw [ENNReal.toReal_mul] at realUpper
  exact h.not_ge (by simpa [measureReal_def] using realUpper)

private def grid {m : ℕ} [NeZero m] (q : ZMod m × ZMod m) : Torus 1 :=
  fun _ => (ZMod.toAddCircle q.1,ZMod.toAddCircle q.2)

theorem alphabet_of_tile (m : ℕ) [NeZero m] (b : ℕ) (bp : 0<b) {T : Pt → Prop}
    (meas : MeasurableSet {p | T p}) (unitBox : {p | T p} ⊆ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (mass : (b:ℝ)-1 < (m:ℝ)^2 * volume.real {p | T p}) (H : Pt → ℝ)
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ H x+H z-2*H y) :
    ∃ D : Finset (ZMod m × ZMod m), b ≤ D.card ∧ ∃ h : ZMod m × ZMod m → ℝ,
      ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*h y < h x+h z := by
  classical
  let U := {o : Torus 1 | ∀ i, T (actual o i)}
  have mu : MeasurableSet U := by
    change MeasurableSet {o : Torus 1 | ∀ i, T (actual o i)}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i : Fin 1 => (HaarOffsetCount.measurable_actual_coordinate i) meas)
  have massU : volume.real U = volume.real {p | T p} := by
    simpa [U] using TileHaarMass.tile_mass 1 meas unitBox
  obtain ⟨o,D,card,live⟩ := translate_hits (grid (m:=m)) mu (b-1) (by
    rw [massU,Nat.cast_sub bp]
    simpa [Pow.pow,Nat.cast_mul,ZMod.card,Fintype.card_prod,sq] using mass)
  let physical := fun q : ZMod m × ZMod m => actual (grid q+o) 0
  refine ⟨D,by omega,H ∘ physical,?_⟩
  intro x hx y hy z hz row ne
  have mid : grid x+o+(grid z+o)=grid y+o+(grid y+o) := by
    have r : grid x + grid z = grid y + grid y := by
      funext i
      apply Prod.ext <;> simp only [grid,Pi.add_apply,Prod.fst_add,Prod.snd_add,← map_add]
      · exact congrArg ZMod.toAddCircle (congrArg Prod.fst row)
      · exact congrArg ZMod.toAddCircle (congrArg Prod.snd row)
    calc
      _ = (grid x+grid z)+(o+o) := by abel
      _ = (grid y+grid y)+(o+o) := congrArg (fun v => v+(o+o)) r
      _ = _ := by abel
  have rowGain := gain _ _ _ (live x hx 0) (live y hy 0) (live z hz 0) (actual_midpoint mid 0)
  have distinct : physical x ≠ physical z := by
    intro eqn
    have repr (t : UnitAddCircle) : ((representative t : ℝ) : UnitAddCircle) = t :=
      (AddCircle.equivIco 1 0).symm_apply_apply t
    have i1 := congrArg (fun t : Pt => ((t.1:ℝ) : UnitAddCircle)) eqn
    have i2 := congrArg (fun t : Pt => ((t.2:ℝ) : UnitAddCircle)) eqn
    simp only [physical,actual,grid,Pi.add_apply,Prod.fst_add,Prod.snd_add,
      repr,add_left_inj,ZMod.toAddCircle_inj] at i1 i2
    exact ne (Prod.ext i1 i2)
  have gap : 0 < RefinedTileHeight.chord (physical x) (physical z) := by
    by_contra! h
    unfold RefinedTileHeight.chord at h
    apply distinct
    apply Prod.ext <;> nlinarith [sq_nonneg ((physical x).1-(physical z).1),
      sq_nonneg ((physical x).2-(physical z).2)]
  change _ ≤ H (physical x)+H (physical z)-2*H (physical y) at rowGain
  exact (sub_pos.mp (gap.trans_le rowGain))

#print axioms alphabet_of_tile
end
end PlanarFiniteAlphabet
