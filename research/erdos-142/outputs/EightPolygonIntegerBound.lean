import EightTileArea
import EightScoreReturns
import ZeroTagExtension
import PlanarTileIntegerBound

/-! An unconditional integer lower bound for the eight physical polygons. -/
namespace EightPolygonIntegerBound
open RefinedRowGeometry MeasureTheory Set Filter Real
noncomputable section

abbrev theta : ℝ := 6937277575883/23625000000000
def tile (p : Pt) := SevenTileHeight.tile p ∨ EightTileArea.extra p
private def sheet (w : Pt) := EightTileArea.extra (lift w 0 0)

private theorem facets {w : Pt} (h : sheet w) :
    ZeroTagExtension.carrier w ∧ 0 ≤ a w ∧ a w ≤ 1/4 ∧
      509/1500-(19/50)*a w ≤ n w := by
  dsimp [sheet,EightTileArea.extra,lift] at h
  obtain ⟨hl,ht,hb⟩ := h
  have geom : unitOpen w ∧ 1/60000 < n w ∧ n w < 1/3 := by
    simp only [unitOpen,n]
    repeat' first | apply And.intro | linarith
  exact ⟨⟨geom.1,geom.2.1,geom.2.2,Or.inl ⟨rfl,rfl⟩⟩,
    by unfold a; linarith,by unfold a; linarith,by unfold a n; linarith⟩

private theorem safe_sheet : ZeroTagExtension.safe sheet := by
  intro e m he ep mp half
  have f := facets he
  obtain ⟨el,_,_,_⟩ := SevenRowGeometry.parameters ep
  obtain ⟨ml,mu,ma,ms⟩ := SevenRowGeometry.parameters mp
  exact EightScoreReturns.mixed_zero ⟨by linarith,f.2.1,f.2.2.1⟩
    ⟨by linarith,mu,ma,ms⟩ half f.2.2.2

private theorem to_extended {p : Pt} (hp : tile p) : ZeroTagExtension.tile sheet p := by
  rcases hp with (h | ⟨w,i,j,h,rfl⟩) | h
  · exact Or.inl h
  · exact Or.inr ⟨w,i,j,Or.inl h,rfl⟩
  · let w : Pt := (2*p.1,2*p.2)
    have ident : lift w 0 0 = p := by ext <;> simp [lift,w]
    have hs : sheet w := by unfold sheet; rwa [ident]
    exact Or.inr ⟨w,0,0,Or.inr ⟨rfl,rfl,hs,(facets hs).1⟩,ident.symm⟩

theorem exact_area_and_admissible :
    volume {p : Pt | tile p} = ENNReal.ofReal theta ∧
    MeasurableSet {p : Pt | tile p} ∧
    ∃ (h : Pt → ℝ) (B : ℝ), Measurable h ∧ (∀ p, tile p → 0 ≤ h p ∧ h p ≤ B) ∧
      (∀ x y z, tile x → tile y → tile z → ModRow x y z →
        RefinedTileHeight.chord x z ≤ h x+h z-2*h y) := by
  let M : ℝ := 100000000000000
  have hM : 0 ≤ M := by norm_num [M]
  obtain ⟨B,hb⟩ := ZeroTagExtension.bounded (E:=sheet) hM RefinedOldHeight.old_bounds
  exact ⟨EightTileArea.volume_tile,SevenTileHeight.tile_measurable.union EightTileArea.measurable_extra,
    SevenTileHeight.height RefinedOldHeight.oldHeight M,B,
    SevenTileHeight.height_measurable RefinedOldHeight.measurable_oldHeight M,
    fun _ h => hb _ (to_extended h),
    fun _ _ _ hx hy hz => ZeroTagExtension.gain safe_sheet hM RefinedOldHeight.old_bounds
      RefinedOldHeight.old_gain (to_extended hx) (to_extended hy) (to_extended hz)⟩

/-- A strict improvement over the seven-polygon coefficient, with the
integer Roth number as conclusion for every positive asymptotic error. -/
theorem improved_integer_lower_bound :
    SevenCoefficient.coefficient theta < SevenCoefficient.coefficient (17164320660371/58500000000000) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*(2:ℝ)^(-(SevenCoefficient.coefficient theta+ε)*sqrt (logb 2 N)) ≤
      (rothNumberNat N : ℝ) := by
  obtain ⟨vol,meas,h,B,hh,hb,hg⟩ := exact_area_and_admissible
  have mreal : theta ≤ volume.real {p : Pt | tile p} := by
    rw [measureReal_def,vol,ENNReal.toReal_ofReal (by norm_num [theta])]
  refine ⟨SevenCoefficient.coefficient_lt_of_area_gt (by norm_num) (by norm_num [theta]) (by norm_num [theta]),?_⟩
  exact PlanarTileIntegerBound.eventual_lower_bound meas
    (fun _ hp => ZeroTagExtension.physical_unit (to_extended hp)) hh hb hg
    (by norm_num [theta]) (by norm_num [theta]) mreal

#print axioms exact_area_and_admissible
#print axioms improved_integer_lower_bound
end
end EightPolygonIntegerBound
