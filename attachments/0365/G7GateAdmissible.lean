import HorizonGateHeadline

/-! G7 (Grok): the record witness, with one explicit height, is an admissible
block in the sense of equation (2) of the paper, and has area at least θ_W.
This packages the Lean facts that the proof of Theorem 1.4 cites. -/
namespace G7GateAdmissible
open Set Real MeasureTheory
open RefinedRowGeometry (Pt unitOpen ModRow)
open RefinedTileHeight (chord)
open HorizonGateMass (oldWitness newWitness witness)
noncomputable section

theorem gate_block_admissible : ∃ H : Pt → ℝ, ∃ K : ℝ,
    MeasurableSet witness ∧ Measurable H ∧
    (∀ p ∈ witness, unitOpen p ∧ 0 ≤ H p ∧ H p ≤ K) ∧
    (∀ x y z, x ∈ witness → y ∈ witness → z ∈ witness → ModRow x y z →
      chord x z ≤ H x + H z - 2 * H y) ∧
    (2989257505675837/10000000000000000 : ℝ) ≤ volume.real witness := by
  obtain ⟨_,h,B,mh,bh,gh⟩ := HorizonCornerBase.params.admissible_scorePatch
  obtain ⟨_,mh₂,bh₂,gh₂⟩ := TopPatchTransfer.admissible HorizonCornerHeadline.geometry mh
    (fun p hp => bh p (HorizonCornerMass.old_mem hp).1)
    (fun x y z hx hy hz => gh x y z (HorizonCornerMass.old_mem hx).1
      (HorizonCornerMass.old_mem hy).1 (HorizonCornerMass.old_mem hz).1)
  obtain ⟨hm,hh,hb,hg⟩ := ConvexPatchTransfer.admissible HorizonGateHeadline.geometry mh₂
    (fun p hp => bh₂ p (HorizonGateMass.old_mem hp).1)
    (fun x y z hx hy hz => gh₂ x y z (HorizonGateMass.old_mem hx).1
      (HorizonGateMass.old_mem hy).1 (HorizonGateMass.old_mem hz).1)
  refine ⟨_, _, hm, hh, fun p hp => ⟨?_, hb p hp⟩, fun x y z hx hy hz r => hg x y z hx hy hz r, ?_⟩
  · exact hp.elim (HorizonGateHeadline.geometry.old_unit p) (HorizonGateHeadline.geometry.patch_unit p)
  · have box : witness ⊆ Icc ((0:ℝ),(0:ℝ)) (1,1) := by
      intro p hp
      have u : unitOpen p := hp.elim (HorizonGateHeadline.geometry.old_unit p)
        (HorizonGateHeadline.geometry.patch_unit p)
      exact ⟨⟨u.1.le,u.2.2.1.le⟩,⟨u.2.1.le,u.2.2.2.le⟩⟩
    have finite : volume witness < ⊤ :=
      (measure_mono box).trans_lt isCompact_Icc.measure_lt_top
    have sep : Disjoint oldWitness newWitness := by
      apply Set.disjoint_left.mpr
      intro p ho hn
      exact HorizonGateHeadline.geometry.disjoint p hn ho
    have mass := ENNReal.toReal_mono finite.ne (HorizonGateMass.total_mass sep)
    rw [ENNReal.toReal_ofReal (by norm_num [HorizonGateMass.areaFloor])] at mass
    show _ ≤ (volume witness).toReal
    simpa [HorizonGateMass.areaFloor] using mass

end
end G7GateAdmissible

#print axioms G7GateAdmissible.gate_block_admissible
