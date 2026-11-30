import RidgePoleTradeHeight
import RidgePoleTradeArea
import HorizonCornerMass

namespace RidgePoleTrade
open Set MeasureTheory
open HorizonRidgeParameters
open RefinedRowGeometry (Pt)
noncomputable section
abbrev chosen := HorizonCornerBase.params
def theta : ℝ := 4404857790929357/15000000000000000
def chosenTile := chosen.tile (patch chosen (1/100))

theorem chosen_mass : theta≤volume.real {p | chosenTile p} := by
  have base : HorizonCornerMass.oldWitness⊆{p | chosen.tile chosen.scorePatch p} :=
    fun _ h => (HorizonCornerMass.old_mem h).1
  have sub := HorizonCornerMass.old_mass.trans (measure_mono base)
  have trade := area_cost chosen (by norm_num : 0≤(1/100:ℝ)) (by norm_num)
  have comb := sub.trans trade
  have box : {p | chosenTile p} ⊆ (Icc (0:ℝ) 1) ×ˢ (Icc 0 1) := by
    intro p hp
    have hu := HorizonRidgeParameters.Data.tile_unit p hp
    exact ⟨⟨hu.1.le,hu.2.1.le⟩,hu.2.2.1.le,hu.2.2.2.le⟩
  have fin : volume {p | chosenTile p}≠⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono box)
  change ENNReal.ofReal _ ≤ volume {p | chosenTile p}+ENNReal.ofReal _ at comb
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) comb
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] at real
  change theta≤(volume {p | chosenTile p}).toReal
  unfold theta
  linarith only [real]

theorem chosen_cap : cap chosen (1/100) 500≤(2:ℝ)^967 := by
  norm_num [cap,offset,factor,ceiling,ParametricSlantOld.M,HorizonCornerBase.params]
  exact_mod_cast (show (192000000000000000000000007:ℕ)+
    192000000000000000000000012000000000000000000000000*(1+128*3^500)+1 ≤ 2^967 by decide +kernel)

theorem finite_certificate (N : ℕ) :
    RadixBoundOptimization.FiniteBound N theta ((2:ℝ)^967) (rothNumberNat N:ℝ) := by
  obtain ⟨hm,V,mv,bv,gain⟩ := admissible chosen (s:=1/100) (by norm_num) (by norm_num) 100
    (by norm_num [HorizonCornerBase.params])
  have bnd (p : Pt) (hp : chosenTile p) : 0≤V p ∧ V p≤(2:ℝ)^967 :=
    ⟨(bv p hp).1,(bv p hp).2.trans chosen_cap⟩
  have cert := PlanarTileIntegerBound.finite_bound hm HorizonRidgeParameters.Data.tile_unit mv
    bnd gain (show 0≤theta by norm_num [theta]) chosen_mass N
  rwa [max_eq_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=967))] at cert

#print axioms chosen_mass
#print axioms chosen_cap
#print axioms finite_certificate
end
end RidgePoleTrade
