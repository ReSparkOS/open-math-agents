import CircleMassVariational

/-! Independent conventional statement with positive integer interval length,
literal Haar events, and the closed formula for the count of increasing rows. -/
namespace CircleMassAudit
open MeasureTheory
noncomputable section

theorem exact_row_count (N : ℕ) :
    (OrbitHaarDeletion.indices N).card = (N-1)^2/4 := by
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' N
  · cases k with
    | zero => decide
    | succ k =>
      have h := (OrbitHaarDeletion.card_indices_parity (k+1)).1
      have h' : (OrbitHaarDeletion.indices (2*(k+1))).card=k*k+k := by nlinarith
      rw [h',show 2*(k+1)-1=2*k+1 by omega,show (2*k+1)^2=4*(k*k+k)+1 by ring]
      omega
  · rw [(OrbitHaarDeletion.card_indices_parity k).2,
      show 2*k+1-1=2*k by omega,show (2*k)^2=4*(k*k) by ring]
    omega

theorem centered_supremum {N : ℕ} (hn : 0<N) :
    let V : ℝ := sSup {r : ℝ | ∃ U : Set UnitAddCircle, MeasurableSet U ∧
      r = N * volume.real U - (((N-1)^2/4 : ℕ):ℝ) *
        volume.real {p : UnitAddCircle × UnitAddCircle |
          p.1-p.2∈U ∧ p.1∈U ∧ p.1+p.2∈U}}
    (31/128:ℝ)*rothNumberNat N ≤ V ∧ V ≤ rothNumberNat N := by
  have sets : CircleMassVariational.scores N =
      {r : ℝ | ∃ U : Set UnitAddCircle, MeasurableSet U ∧
        r = N * volume.real U - (((N-1)^2/4 : ℕ):ℝ) *
          volume.real {p : UnitAddCircle × UnitAddCircle |
            p.1-p.2∈U ∧ p.1∈U ∧ p.1+p.2∈U}} := by
    ext r
    constructor <;> rintro ⟨U,hm,rfl⟩ <;> refine ⟨U,hm,?_⟩ <;>
      unfold CircleMassVariational.score <;>
      rw [exact_row_count,CircleMassVariational.mass_conventions_agree hm] <;> rfl
  simpa only [CircleMassVariational.capacity,sets] using
    CircleMassVariational.capacity_comparison hn

theorem measurable_witness {N : ℕ} (hn : 0<N) :
    ∃ U : Set UnitAddCircle, MeasurableSet U ∧
      volume.real U = (rothNumberNat N:ℝ)/(4*N) ∧
      volume.real {p : UnitAddCircle × UnitAddCircle |
        p.1-p.2∈U ∧ p.1∈U ∧ p.1+p.2∈U} =
          (rothNumberNat N:ℝ)/(32*(N:ℝ)^2) := by
  obtain ⟨U,hm,hu,hr,_⟩ := CircleMassVariational.exists_lower_witness hn
  rw [CircleMassVariational.mass_conventions_agree hm] at hr
  exact ⟨U,hm,hu,hr⟩

#print axioms exact_row_count
#print axioms centered_supremum
#print axioms measurable_witness
end
end CircleMassAudit
