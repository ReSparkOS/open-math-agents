import TileHaarMass
import HeavyHeightSlice
import RadixBoundOptimization
import SevenCoefficient

/-! A planar set of any shape, with a uniform squared-chord height gain on
modular midpoint rows, gives a lower bound for the integer Roth number.
The density parameter only has to be a lower bound on its actual area. -/
namespace PlanarTileIntegerBound
open MeasureTheory Real Filter RefinedRowGeometry
noncomputable section

theorem finite_bound {T : Pt → Prop} {h : Pt → ℝ} {B θ : ℝ}
    (hT : MeasurableSet {p | T p}) (unit : ∀ p, T p → unitOpen p)
    (hh : Measurable h) (bound : ∀ p, T p → 0 ≤ h p ∧ h p ≤ B)
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x + h z - 2*h y)
    (hθ : 0 ≤ θ) (area : θ ≤ volume.real {p | T p}) (N : ℕ) :
    RadixBoundOptimization.FiniteBound N θ (max 1 B) (rothNumberNat N : ℝ) := by
  intro k M J _ hM room cap
  have bounds p (hp : T p) : 0 ≤ h p ∧ h p ≤ max 1 B :=
    ⟨(bound p hp).1, (bound p hp).2.trans (le_max_right _ _)⟩
  have box : {p : Pt | T p} ⊆ (Set.Ico (0:ℝ) 1) ×ˢ (Set.Ico 0 1) := by
    intro p hp
    have u := unit p hp
    exact ⟨⟨u.1.le,u.2.1⟩,⟨u.2.2.1.le,u.2.2.2⟩⟩
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  have den : 0 < 2*(M:ℝ)^2 := by positivity
  have bpos : (0:ℝ) ≤ max 1 B := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have bj : 0 ≤ 2*(M:ℝ)^2*k*(max 1 B) := by positivity
  have jp : 0 < (J:ℝ) := bj.trans_lt cap
  have bins : (k:ℝ)*max 1 B < (J:ℝ)/(2*(M:ℝ)^2) := by
    apply (lt_div_iff₀ den).2
    linarith only [cap]
  have q := HeavyHeightSlice.radix_tile_bound hT hh bounds gain hM room
    (by exact_mod_cast jp : 0 < J) bins
  change (N:ℝ)*volume.real {x : IntegerHeightSlice.Torus k |
      ∀ i, T (IntegerHeightSlice.actual x i)} ≤ (J:ℝ)*(rothNumberNat N:ℝ) at q
  rw [TileHaarMass.tile_mass k hT box] at q
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ area k) (Nat.cast_nonneg N)).trans q

/-- Conversion including the positive error in the leading coefficient. -/
theorem convert_error {θ x : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hx : 1 ≤ x) (ε : ℝ) :
    (2:ℝ)^(-(SevenCoefficient.coefficient θ+ε)*sqrt (logb 2 x)) =
      exp (-(2*sqrt (-log θ)+ε*sqrt (log 2))*sqrt (log x)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ -log θ := (neg_pos.mpr (log_neg hθ hθ')).le
  have hx' := log_nonneg hx
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  rw [SevenCoefficient.coefficient,logb,logb,one_div,log_inv,sqrt_div ht,sqrt_div hx']
  set v := sqrt (log 2)
  have hv : v ≠ 0 := (sqrt_pos.2 h₂).ne'
  have hs : v^2 = log 2 := sq_sqrt h₂.le
  rw [← hs]
  field_simp

/-- A directly usable lower bound for any planar squared-chord tile. -/
theorem eventual_lower_bound {T : Pt → Prop} {h : Pt → ℝ} {B θ : ℝ}
    (hT : MeasurableSet {p | T p}) (unit : ∀ p, T p → unitOpen p)
    (hh : Measurable h) (bound : ∀ p, T p → 0 ≤ h p ∧ h p ≤ B)
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x + h z - 2*h y)
    (hθ : 0 < θ) (hθ1 : θ < 1) (area : θ ≤ volume.real {p | T p}) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+ε)*sqrt (logb 2 N))
      ≤ (rothNumberNat N : ℝ) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have natBound := RadixBoundOptimization.eventually_leading (r:=fun N => (rothNumberNat N:ℝ))
    hθ hθ1 (le_max_left 1 B) (fun N => by positivity)
    (fun N _ => finite_bound hT unit hh bound gain hθ.le area N) (mul_pos he (sqrt_pos.2 h₂))
  filter_upwards [natBound,eventually_ge_atTop (1:ℕ)] with N hn hp
  rwa [convert_error hθ hθ1 (by exact_mod_cast hp)]

/-- The height may have any finite lower bound. Subtracting that bound
preserves the midpoint gain and reduces to the nonnegative formulation. -/
theorem eventual_lower_bound_of_two_sided {T : Pt → Prop} {h : Pt → ℝ} {lo hi θ : ℝ}
    (hT : MeasurableSet {p | T p}) (unit : ∀ p, T p → unitOpen p)
    (hh : Measurable h) (bound : ∀ p, T p → lo ≤ h p ∧ h p ≤ hi)
    (gain : ∀ x y z, T x → T y → T z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ h x + h z - 2*h y)
    (hθ : 0 < θ) (hθ1 : θ < 1) (area : θ ≤ volume.real {p | T p}) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient θ+ε)*sqrt (logb 2 N))
      ≤ (rothNumberNat N : ℝ) := by
  apply eventual_lower_bound (h:=fun p => h p-lo) (B:=hi-lo) hT unit (hh.sub measurable_const)
    _ _ hθ hθ1 area ε he
  · intro p hp
    exact ⟨sub_nonneg.mpr (bound _ hp).1,sub_le_sub_right (bound _ hp).2 _⟩
  · intro x y z hx hy hz row
    linarith only [gain x y z hx hy hz row]

#print axioms finite_bound
#print axioms eventual_lower_bound
#print axioms eventual_lower_bound_of_two_sided
end
end PlanarTileIntegerBound
