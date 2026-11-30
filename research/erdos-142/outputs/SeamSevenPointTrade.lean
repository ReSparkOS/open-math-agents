import SeamSevenPointBarrier
namespace SeamSevenPointBarrier
open Set MeasureTheory
open RefinedRowGeometry (Pt ModRow)
open RefinedTileHeight (chord)
noncomputable section

private def off : Fin 6 → Pt := ![(2/18,-8/18),(4/18,2/18),(6/18,-6/18),
  (7/18,-1/18),(10/18,-4/18),(11/18,1/18)]
private def band (i : Fin 6) : Set Pt :=
  {q | 255/1000+(off i).1 ≤ q.1 ∧ q.1 ≤ 269/1000+(off i).1}
private theorem apart : Pairwise (fun i j => Disjoint (band i) (band j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro q ⟨a,b⟩ ⟨c,d⟩
  fin_cases i <;> fin_cases j <;> norm_num [off] at * <;> linarith

/-- Every measurable admissible edit loses at least as much area from the G10 witness
as it adds inside this rectangle. Additions elsewhere are unrestricted. -/
theorem area_trade (S : Set Pt) (hs : MeasurableSet S) (H : Pt → ℝ)
    (gain : ∀ a m b, a∈S → m∈S → b∈S → ModRow a m b → chord a b ≤ H a+H b-2*H m) :
    volume (S ∩ {q | patch q}) ≤ volume (SeamPoleMass.witness \ S) := by
  classical
  letI : (volume : Measure Pt).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
    infer_instance
  let D (i : Fin 6) := (SeamPoleMass.witness \ S) ∩ band i
  have hmW : MeasurableSet SeamPoleMass.witness :=
    HorizonSeamMass.measurable_old.union SeamPoleMass.measurable_new
  have hm (i) : MeasurableSet (D i) := (hmW.diff hs).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  have dis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun i j hij => (apart hij).mono inter_subset_right inter_subset_right
  let T (i : Fin 6) := (fun q : Pt => q + off i) ⁻¹' D i
  have cov : S ∩ {q | patch q} ⊆ ⋃ i, T i := by
    rintro q ⟨s,p⟩
    obtain ⟨a,b,c,d,e,f⟩ := retained q p
    have mem (i : Fin 6) : q+off i ∈ SeamPoleMass.witness := by
      fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact f
    have miss : ∃ i, q+off i ∉ S := by
      by_contra! allin
      exact impossible q H S gain (by simpa [p0] using s)
        (allin 0) (allin 1) (allin 2) (allin 3) (allin 4) (allin 5)
    obtain ⟨i,missing⟩ := miss
    apply Set.mem_iUnion.mpr
    exact ⟨i,⟨⟨mem i,missing⟩,add_le_add_left p.1 _,add_le_add_left p.2.1 _⟩⟩
  calc
    _ ≤ volume (⋃ i, T i) := measure_mono cov
    _ ≤ ∑' i, volume (T i) := measure_iUnion_le _
    _ = ∑' i, volume (D i) := tsum_congr fun i => measure_preimage_add_right volume (off i) (D i)
    _ = volume (⋃ i, D i) := (measure_iUnion dis hm).symm
    _ ≤ _ := measure_mono (Set.iUnion_subset fun _ => inter_subset_left)

#print axioms area_trade
end
end SeamSevenPointBarrier
