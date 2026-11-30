import RidgeFineCoefficient
import RidgeTile
import RidgeFootprintFine

/-! An unconditional integer Roth number bound from the 358-trapezoid ridge witness. -/
namespace RidgeFineHeadline
open Real Filter MeasureTheory RidgeParameters RidgeAreaFineWindow RidgeFineCoefficient
noncomputable section

theorem explicit_integer_lower_bound : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * (2 : ℝ)^(-2.646363597 * sqrt (logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨_,H,B,meas,bounds,rows⟩ := improved.admissible_scorePatch
  let c := SevenCoefficient.coefficient areaFloor
  have h := PlanarTileIntegerBound.eventual_lower_bound
    (T:=fun p => p ∈ witness) (h:=H) (B:=B) (θ:=areaFloor)
    measurable_witness (fun p hp => Data.tile_unit p (RidgeFootprintFine.witness_subset hp)) meas
    (fun p hp => bounds p (RidgeFootprintFine.witness_subset hp))
    (fun x y z hx hy hz => rows x y z (RidgeFootprintFine.witness_subset hx)
      (RidgeFootprintFine.witness_subset hy) (RidgeFootprintFine.witness_subset hz))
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
end RidgeFineHeadline

