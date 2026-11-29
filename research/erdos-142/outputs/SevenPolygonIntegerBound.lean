import TileHaarMass
import HeavyHeightSlice
import RadixBoundOptimization

/-! An unconditional finite bound for the integer Roth number from the
seven-polygon tile. The height constant is fixed before all integer parameters. -/
namespace SevenPolygonIntegerBound

noncomputable abbrev theta : ℝ := 17164320660371/58500000000000

theorem finite_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ k M N J : ℕ,
    0 < M → N < M^(2*k) → 0 < J → (k:ℝ)*B < (J:ℝ)/(2*(M:ℝ)^2) →
    (N:ℝ)*theta^k ≤ (J:ℝ)*(rothNumberNat N:ℝ) := by
  obtain ⟨_,hT,h,b,hh,hb,hg⟩ := SevenTileArea.exact_area_and_admissible
  refine ⟨max 1 b,le_max_left _ _,?_⟩
  intro k M N J hM room hJ cap
  have bound p (hp : SevenTileHeight.tile p) :=
    And.intro (hb p hp).1 (le_trans (hb p hp).2 (le_max_right 1 b))
  have q := HeavyHeightSlice.radix_tile_bound hT hh bound hg hM room hJ cap
  change (N:ℝ)*MeasureTheory.volume.real
    {x : IntegerHeightSlice.Torus k | ∀ i, SevenTileHeight.tile (IntegerHeightSlice.actual x i)}
    ≤ (J:ℝ)*(rothNumberNat N:ℝ) at q
  rwa [TileHaarMass.seven_tile_mass] at q

#print axioms finite_bound

private theorem selection_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ,
    RadixBoundOptimization.FiniteBound N theta B (rothNumberNat N : ℝ) := by
  obtain ⟨B,hB,h⟩ := finite_bound
  refine ⟨B,hB,?_⟩
  intro N k M J _ hM room cap
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have pos : (0:ℝ) < 2*(M:ℝ)^2 := by positivity
  have nonneg : 0 ≤ 2*(M:ℝ)^2*k*B := by positivity
  have hJ : 0 < (J:ℝ) := lt_of_le_of_lt nonneg cap
  apply h k M N J hM room (by exact_mod_cast hJ)
  apply (lt_div_iff₀ pos).2
  linarith only [cap]

/-- Fully quantitative integer theorem with natural logarithms, valid from N=1.
The same B works at every N. -/
theorem optimized_integer_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
    (N:ℝ)*theta*Real.exp (-2*Real.sqrt ((-Real.log theta)*Real.log N)) /
      (12*B*(1+Real.sqrt (Real.log N/(-Real.log theta)))) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨B,hB,count⟩ := selection_bound
  exact ⟨B,hB,fun N hN => RadixBoundOptimization.optimized hN (by norm_num [theta])
    (by norm_num [theta]) hB (by positivity) (count N)⟩

open Filter in
theorem leading_integer_bound (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.exp (-(2*Real.sqrt (-Real.log theta)+ε)*
      Real.sqrt (Real.log N)) ≤ (rothNumberNat N : ℝ) := by
  obtain ⟨B,hB,count⟩ := selection_bound
  exact RadixBoundOptimization.eventually_leading (by norm_num [theta])
    (by norm_num [theta]) hB (fun N => by positivity) (fun N _ => count N) he

#print axioms optimized_integer_bound
#print axioms leading_integer_bound

end SevenPolygonIntegerBound
