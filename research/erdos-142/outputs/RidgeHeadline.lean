import RidgeCoefficient
import RidgeTile
import RidgeFootprint

/-! An unconditional integer Roth number bound from the 49-trapezoid ridge witness. -/
namespace RidgeHeadline
open Real Filter MeasureTheory RidgeParameters RidgeAreaWindow RidgeCoefficient
noncomputable section

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * (2 : ℝ)^(-2.646369757 * sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,meas,bounds,rows⟩ := improved.admissible_scorePatch
  let c := SevenCoefficient.coefficient areaFloor
  have h := PlanarTileIntegerBound.eventual_lower_bound
    (T:=fun p => p ∈ witness) (h:=H) (B:=B) (θ:=areaFloor)
    measurable_witness (fun p hp => Data.tile_unit p (RidgeFootprint.witness_subset hp)) meas
    (fun p hp => bounds p (RidgeFootprint.witness_subset hp))
    (fun x y z hx hy hz => rows x y z (RidgeFootprint.witness_subset hx)
      (RidgeFootprint.witness_subset hy) (RidgeFootprint.witness_subset hz))
    (by norm_num [areaFloor]) (by norm_num [areaFloor]) (by
      change areaFloor ≤ volume.real witness
      rw [measureReal_def, volume_witness, ENNReal.toReal_ofReal (by norm_num [area])]
      norm_num [areaFloor,area])
    (bound - c) (sub_pos.mpr coefficient_lt)
  change ∀ᶠ N : ℕ in atTop, (N:ℝ)*(2:ℝ)^(-(c+(bound-c))*sqrt (logb 2 N))
    ≤ (rothNumberNat N : ℝ) at h
  rw [show c+(bound-c)=bound by ring] at h
  exact h

#print axioms explicit_integer_lower_bound
end
end RidgeHeadline

