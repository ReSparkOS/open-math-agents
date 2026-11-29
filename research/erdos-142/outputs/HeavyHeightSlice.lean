import HaarOffsetCount
import RadixHeightSlope
import Mathlib.MeasureTheory.Measure.Real

/-! Pigeonholing the summed height on a product of actual torus tiles. -/
namespace HeavyHeightSlice
open MeasureTheory Set IntegerHeightSlice RefinedRowGeometry
noncomputable section

def base (k : ℕ) (T : Pt → Prop) : Set (Torus k) := {x | ∀ i, T (actual x i)}

theorem rep_measurable : Measurable representative :=
  HaarOffsetCount.measurable_representative

theorem actual_measurable {k : ℕ} (i : Fin k) : Measurable (fun x : Torus k => actual x i) :=
  HaarOffsetCount.measurable_actual_coordinate i

theorem measurable_base {T : Pt → Prop} (hT : MeasurableSet {x | T x}) (k : ℕ) :
    MeasurableSet (base k T) := by
  have eqn : base k T = ⋂ i, (fun x : Torus k => actual x i) ⁻¹' {x | T x} := by
    ext x; simp [base]
  rw [eqn]
  exact MeasurableSet.iInter fun i => hT.preimage (actual_measurable i)

theorem measurable_slice {k : ℕ} {T : Pt → Prop} {h : Pt → ℝ}
    (hT : MeasurableSet {x | T x}) (hh : Measurable h) (l w : ℝ) :
    MeasurableSet {x : Torus k | slice T h l w x} :=
  HaarOffsetCount.measurable_slice hT hh l w

theorem heavy {k J : ℕ} {T : Pt → Prop} {h : Pt → ℝ} {B w : ℝ}
    (hJ : 0 < J) (hw : 0 < w) (cap : (k:ℝ)*B < (J:ℝ)*w)
    (bound : ∀ p, T p → 0 ≤ h p ∧ h p ≤ B) :
    ∃ j : Fin J, volume.real (base k T) ≤
      (J:ℝ)*volume.real {x : Torus k | slice T h ((j.val:ℝ)*w) w x} := by
  classical
  let window (j : Fin J) : Set (Torus k) := {x | slice T h ((j.val:ℝ)*w) w x}
  have cover : base k T ⊆ ⋃ j, window j := by
    intro x hx
    have pos : 0 ≤ total h x := Finset.sum_nonneg fun i _ => (bound _ (hx i)).1
    have le : total h x ≤ (k:ℝ)*B := by
      simpa [total] using (Finset.sum_le_sum (s:=Finset.univ)
        (fun (i : Fin k) _ => (bound _ (hx i)).2))
    let j := ⌊total h x/w⌋₊
    have lo : (j:ℝ) ≤ total h x/w := Nat.floor_le (div_nonneg pos hw.le)
    have hi : total h x/w < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have jlt : j < J := by
      have : (j:ℝ) < J := lt_of_le_of_lt lo ((div_lt_iff₀ hw).2 (lt_of_le_of_lt le cap))
      exact_mod_cast this
    refine mem_iUnion.mpr ⟨⟨j,jlt⟩,hx,(le_div_iff₀ hw).mp lo,?_⟩
    simpa only [add_mul,one_mul] using (div_lt_iff₀ hw).mp hi
  have stage := le_trans (measureReal_mono (μ:=volume) cover)
    (measureReal_iUnion_fintype_le (μ:=volume) window)
  by_contra! outside
  have : NeZero J := ⟨hJ.ne'⟩
  have each (j : Fin J) : volume.real (window j) < volume.real (base k T)/(J:ℝ) := by
    apply (lt_div_iff₀ (by exact_mod_cast hJ)).2
    simpa [window,mul_comm] using outside j
  have small := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => each j)
  have pos : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp at small
  rw [mul_div_cancel₀ _ pos] at small
  exact (not_lt_of_ge stage) small

/-- A deterministic lower bound on the integer Roth number for any measurable
planar tile with bounded midpoint height, using the explicit base-M slope. -/
theorem radix_tile_bound {k M N J : ℕ} {T : Pt → Prop} {h : Pt → ℝ} {B : ℝ}
    (hT : MeasurableSet {p | T p}) (hh : Measurable h)
    (bound : ∀ p, T p → 0 ≤ h p ∧ h p ≤ B)
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x + h z - 2 * h y)
    (hM : 0 < M) (room : N < M ^ (2*k)) (hJ : 0 < J)
    (cap : (k:ℝ)*B < (J:ℝ)/(2*(M:ℝ)^2)) :
    (N:ℝ) * volume.real (base k T) ≤ (J:ℝ) * (rothNumberNat N : ℝ) := by
  let w := RadixHeightSlope.width M
  have hw : 0 < w := by
    have pos : (0:ℝ) < M := by exact_mod_cast hM
    dsimp [w, RadixHeightSlope.width]
    positivity
  have cap' : (k:ℝ)*B < (J:ℝ)*w := by
    simpa [w, RadixHeightSlope.width, div_eq_mul_inv] using cap
  obtain ⟨j,hj⟩ := heavy hJ hw cap' bound
  let U := {x : Torus k | slice T h ((j.val:ℝ)*w) w x}
  have lower : (N:ℝ)*volume.real U ≤ (rothNumberNat N : ℝ) :=
    HaarOffsetCount.measure_times_N_le_roth hT hh gain (RadixHeightSlope.radix_avoids k M N hM room)
  calc
    _ ≤ (N:ℝ)*((J:ℝ)*volume.real U) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (J:ℝ)*((N:ℝ)*volume.real U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

#print axioms heavy
#print axioms radix_tile_bound
end
end HeavyHeightSlice
