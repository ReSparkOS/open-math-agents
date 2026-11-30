import PlanarFiniteAlphabet
import ShiftedCutIntegerBound
import ShiftedCutConstant

/-! The finite-plane alphabet extracted from the shifted limiting tile, with exact rounding. -/
namespace ShiftedCutAlphabet
open ShiftedCutGeometry ShiftedCutExhaustion MeasureTheory Set IntegerHeightSlice
open scoped ENNReal
noncomputable section

theorem rounded_tile (m : ℕ) (hm : 0<m) :
    ∃ j, let s := trim j
         let T := footprint s
         (⌈(m:ℝ)^2 * ShiftedCutConstant.theta⌉₊ : ℝ)-1 <
            (m:ℝ)^2 * volume.real {p | T p} ∧
         MeasurableSet {p | T p} ∧ ∃ (H : Pt → ℝ) (B : ℝ), Measurable H ∧
          (∀ p, T p → 0≤H p ∧ H p≤B) ∧
          ∀ x y z, T x → T y → T z → ModRow x y z →
            RefinedTileHeight.chord x z ≤ H x+H z-2*H y := by
  let θ := ShiftedCutConstant.theta
  let b := ⌈(m:ℝ)^2*θ⌉₊
  have pos : 0<(m:ℝ)^2 := by positivity
  have tpos : 0<θ := ShiftedCutConstant.theta_pos
  have bp : 0<b := Nat.ceil_pos.mpr (mul_pos pos tpos)
  have hθ : ((b:ℝ)-1)/(m:ℝ)^2 < θ := by
    apply (div_lt_iff₀ pos).2
    have h := Nat.ceil_lt_add_one (mul_pos pos tpos).le
    dsimp [b]
    linarith only [h]
  have blo : 0 ≤ ((b:ℝ)-1)/(m:ℝ)^2 := by
    apply div_nonneg _ pos.le
    have : (1:ℝ) ≤ b := by exact_mod_cast bp
    linarith
  have mass := ShiftedCutIntegerBound.limiting_area
  change ENNReal.ofReal θ ≤ _ at mass
  obtain ⟨j,hj⟩ := approximate_mass (((ENNReal.ofReal_lt_ofReal_iff tpos).2 hθ).trans_le mass)
  have realMass := (ENNReal.toReal_lt_toReal (by finiteness) (finite_mass (trim j))).2 hj
  rw [ENNReal.toReal_ofReal blo] at realMass
  let s := trim j
  have spos : 0<s := trim_pos j
  have small : s≤1/100 := trim_small j
  have scale : s*(43/96+s)≤s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 43/96+s≤(1:ℝ) by linarith) spos.le
  refine ⟨j,?_,ShiftedCutTile.admissible_scorePatch spos (by linarith : s<1/48)
    spos spos spos scale⟩
  change (b:ℝ)-1 < (m:ℝ)^2 * (volume {p | footprint (trim j) p}).toReal
  rw [mul_comm]
  exact (div_lt_iff₀ pos).mp realMass

/-- A height on an actual finite alphabet with the rounded number of letters.
Distinct endpoints force positive height gain. The modulus may be composite. -/
theorem alphabet (m : ℕ) [NeZero m] :
    ∃ D : Finset (ZMod m × ZMod m), ⌈(m:ℝ)^2*ShiftedCutConstant.theta⌉₊ ≤ D.card ∧
      ∃ H : ZMod m × ZMod m → ℝ,
      ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*H y < H x+H z := by
  classical
  let b := ⌈(m:ℝ)^2*ShiftedCutConstant.theta⌉₊
  have hp := NeZero.pos m
  have bp : 0<b := Nat.ceil_pos.mpr (mul_pos (by positivity) ShiftedCutConstant.theta_pos)
  obtain ⟨j,mass,meas,H,_,_,_,gain⟩ := rounded_tile m hp
  let T := footprint (trim j)
  apply PlanarFiniteAlphabet.alphabet_of_tile m b bp meas _ mass H gain
  intro p hp
  have u := ShiftedCutTile.tile_unit p hp
  exact ⟨⟨u.1.le,u.2.1⟩,⟨u.2.2.1.le,u.2.2.2⟩⟩

#print axioms rounded_tile
#print axioms alphabet
end
end ShiftedCutAlphabet
