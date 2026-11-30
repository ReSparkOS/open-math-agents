import OrbitDeletion
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Averaging integer midpoint deletion over Haar-random slopes and offsets
on the unit circle. A point of the parameter space is (slope, offset). -/
namespace OrbitHaarDeletion
open MeasureTheory
open scoped ENNReal Classical

noncomputable section
abbrev Ω := UnitAddCircle × UnitAddCircle
private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

def orbit (i : ℕ) (p : Ω) : UnitAddCircle := i • p.1 + p.2

/-- The standard Haar event indexed by a start and a step on the actual circle. -/
def triple (U : Set UnitAddCircle) : Set Ω :=
  {p | orbit 0 p ∈ U ∧ orbit 1 p ∈ U ∧ orbit 2 p ∈ U}

def Λ (U : Set UnitAddCircle) : ℝ := volume.real (triple U)

def indices (N : ℕ) := OrbitDeletion.rows N (Finset.range N)

private theorem orbit_measurable (i : ℕ) : Measurable (orbit i) := by
  unfold orbit
  fun_prop

theorem triple_measurable {U : Set UnitAddCircle} (hU : MeasurableSet U) :
    MeasurableSet (triple U) :=
  ((orbit_measurable 0) hU).inter (((orbit_measurable 1) hU).inter ((orbit_measurable 2) hU))

/-- A strictly positive integer step has the same normalized Haar law as step one. -/
theorem row_parameters (i : ℕ) {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun p : Ω => (d • p.1, orbit i p)) := by
  have mult : MeasurePreserving (fun s : UnitAddCircle => d • s) := by
    have h := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (n := (d:ℤ)) (by exact_mod_cast hd.ne')
    simpa using h
  change MeasurePreserving _ ((volume : Measure UnitAddCircle).prod volume)
    ((volume : Measure UnitAddCircle).prod volume)
  exact mult.skew_product (g := fun s o => i • s + o)
    (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall (fun s => map_add_left_eq_self _ _))

private theorem visit_preserving (i : ℕ) : MeasurePreserving (orbit i) := by
  have sndP : MeasurePreserving Prod.snd
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) volume :=
    measurePreserving_snd
  exact sndP.comp (row_parameters i (d:=1) (by decide))

def hitEvent (U : Set UnitAddCircle) (i : ℕ) : Set Ω := orbit i ⁻¹' U

def rowEvent (U : Set UnitAddCircle) (q : ℕ × ℕ) : Set Ω :=
  {p | orbit q.1 p ∈ U ∧ orbit (q.1+q.2) p ∈ U ∧ orbit (q.1+2*q.2) p ∈ U}

private theorem row_measurable {U : Set UnitAddCircle} (hU : MeasurableSet U) (q : ℕ × ℕ) :
    MeasurableSet (rowEvent U q) :=
  ((orbit_measurable _) hU).inter (((orbit_measurable _) hU).inter ((orbit_measurable _) hU))

theorem row_volume {U : Set UnitAddCircle} (hU : MeasurableSet U) (i : ℕ) {d : ℕ}
    (hd : 0 < d) : volume (rowEvent U (i,d)) = volume (triple U) := by
  have idset : rowEvent U (i,d) = (fun p : Ω => (d • p.1, orbit i p)) ⁻¹' triple U := by
    ext p
    simp [rowEvent, triple, orbit, two_mul, add_nsmul, two_nsmul, add_assoc, add_comm, add_left_comm]
  exact idset ▸ (row_parameters i hd).measure_preimage (triple_measurable hU).nullMeasurableSet

private def hits (N : ℕ) (U : Set UnitAddCircle) (p : Ω) : Finset ℕ := by
  classical exact (Finset.range N).filter fun i => p ∈ hitEvent U i

private theorem rows_filter (N : ℕ) (U : Set UnitAddCircle) (p : Ω) :
    OrbitDeletion.rows N (hits N U p) =
      (indices N).filter (fun q => p ∈ rowEvent U q) := by
  classical
  ext q
  rw [Finset.mem_filter]
  simp only [indices, OrbitDeletion.rows, hits, Finset.mem_filter, hitEvent, rowEvent,
    Set.mem_preimage, Set.mem_ofPred_eq]
  tauto

private def indicator (E : Set Ω) : Ω → ℝ≥0∞ := E.indicator 1

/-- The alteration bound for every measurable subset of the unit circle.
Both slope and offset are averaged with normalized Haar probability. -/
theorem circle_alteration (N : ℕ) {U : Set UnitAddCircle} (hU : MeasurableSet U) :
    (N : ℝ)*volume.real U - ((indices N).card : ℝ)*Λ U ≤ (rothNumberNat N : ℝ) := by
  classical
  have hhit (i : ℕ) : MeasurableSet (hitEvent U i) := (orbit_measurable i) hU
  have pointwise (p : Ω) : (∑ i ∈ Finset.range N, indicator (hitEvent U i) p) ≤
      ((rothNumberNat N : ℕ) : ℝ≥0∞) + ∑ q ∈ indices N, indicator (rowEvent U q) p := by
    have hn := OrbitDeletion.card_le_roth_add_rows (hits N U p) (Finset.filter_subset ..)
    rw [rows_filter] at hn
    have h' : (↑(hits N U p).card : ℝ≥0∞) ≤ (rothNumberNat N : ℝ≥0∞) +
        (((indices N).filter (fun q => p ∈ rowEvent U q)).card : ℝ≥0∞) := by exact_mod_cast hn
    simpa [hits,indicator,Set.indicator,Finset.sum_boole] using h'
  have total := lintegral_mono (μ := (volume : Measure Ω)) pointwise
  have visit (i : ℕ) : ∫⁻ p : Ω, indicator (hitEvent U i) p = volume U :=
    (lintegral_indicator_one (hhit i)).trans ((visit_preserving i).measure_preimage hU.nullMeasurableSet)
  have row (q : ℕ × ℕ) (hq : q ∈ indices N) :
      ∫⁻ p : Ω, indicator (rowEvent U q) p = volume (triple U) := by
    have dpos := (Finset.mem_filter.mp hq).2.1
    exact (lintegral_indicator_one (row_measurable hU q)).trans (row_volume hU q.1 dpos)
  rw [lintegral_finsetSum (f:=fun i p => indicator (hitEvent U i) p) (Finset.range N)
      (fun i _ => measurable_one.indicator (hhit i)),
    lintegral_add_left measurable_const, lintegral_const,
    lintegral_finsetSum (f:=fun q p => indicator (rowEvent U q) p) (indices N)
      (fun q _ => measurable_one.indicator (row_measurable hU q))] at total
  simp_rw [visit] at total
  rw [Finset.sum_congr rfl row] at total
  have prodprob : (volume : Measure Ω) Set.univ = 1 := by
    change ((volume : Measure UnitAddCircle).prod volume) Set.univ = 1
    exact measure_univ
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,prodprob,mul_one] at total
  have fin : ((rothNumberNat N:ℝ≥0∞) + (indices N).card * volume (triple U)) ≠ ∞ := by finiteness
  have result := ENNReal.toReal_mono fin total
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at result
  simpa [Λ,measureReal_def,ENNReal.toReal_mul] using (sub_le_iff_le_add.mpr
    (show (N:ℝ)*(volume U).toReal ≤ (rothNumberNat N:ℝ) +
      ((indices N).card:ℝ)*(volume (triple U)).toReal by simpa [ENNReal.toReal_mul] using result))

#print axioms row_volume
#print axioms circle_alteration

theorem mem_indices {N x d : ℕ} : (x,d) ∈ indices N ↔ 0<d ∧ x+2*d<N := by
  constructor
  · intro h
    obtain ⟨_,hp⟩ := Finset.mem_filter.mp h
    exact ⟨hp.1,Finset.mem_range.mp hp.2.2.2⟩
  rintro ⟨hd,he⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, hd,Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega),Finset.mem_range.mpr ?_⟩
  change x+2*d<N
  omega

/-- Increasing the interval length by two creates exactly N new rows after
subtracting one from every common difference greater than one. -/
theorem card_indices_add_two (N : ℕ) :
    (indices (N+2)).card = (indices N).card + N := by
  let shift : ℕ × ℕ → ℕ × ℕ := fun q => (q.1,q.2+1)
  let initial : ℕ → ℕ × ℕ := fun x => (x,1)
  have shift_inj : Function.Injective shift := by
    rintro ⟨x,d⟩ ⟨y,e⟩ h
    simpa [shift] using h
  have init_inj : Function.Injective initial := by
    intro x y h
    exact congrArg Prod.fst h
  have split : indices (N+2) =
      (indices N).image shift ∪ (Finset.range N).image initial := by
    ext ⟨x,d⟩
    rw [mem_indices,Finset.mem_union]
    constructor
    · intro ⟨hd,hl⟩
      by_cases e : d=1
      · right
        exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr (by omega),by simp [initial,e]⟩
      · left
        exact Finset.mem_image.mpr ⟨(x,d-1),mem_indices.mpr ⟨by omega,by omega⟩,
          by dsimp [shift]; congr 1; omega⟩
    · rintro (hu | hu)
      · obtain ⟨⟨y,e⟩,hp,eq⟩ := Finset.mem_image.mp hu
        have ⟨e0,el⟩ := mem_indices.mp hp
        obtain ⟨rfl,rfl⟩ : y=x ∧ e+1=d := by simpa [shift] using eq
        omega
      · obtain ⟨y,hp,eq⟩ := Finset.mem_image.mp hu
        have yl := Finset.mem_range.mp hp
        obtain ⟨rfl,rfl⟩ : y=x ∧ 1=d := by simpa [initial] using eq
        omega
  have disj : Disjoint ((indices N).image shift) ((Finset.range N).image initial) := by
    rw [Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨⟨x,d⟩,hin,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hq
    have h := congrArg Prod.snd eq
    have hd := (mem_indices.mp hin).1
    dsimp [initial,shift] at h
    omega
  rw [split,Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ shift_inj,
    Finset.card_image_of_injective _ init_inj,Finset.card_range]

theorem card_indices_parity (k : ℕ) :
    (indices (2*k)).card+k = k*k ∧ (indices (2*k+1)).card=k*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=(2*k+1)+2 by omega,
      card_indices_add_two,card_indices_add_two,ih.2]
    constructor <;> nlinarith [ih.1]

theorem four_card_indices_le (N : ℕ) : 4*(indices N).card ≤ N^2 := by
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' N
  · nlinarith [(card_indices_parity k).1]
  · nlinarith [(card_indices_parity k).2]

#print axioms card_indices_parity
#print axioms four_card_indices_le

end
end OrbitHaarDeletion
