import OrbitHaarDeletion
import ArcMidpointMass

/-! A variational characterization up to the factor 31/128, on the genuine
unit circle and for the ordinary integer interval Roth number. -/
namespace CircleMassVariational
open MeasureTheory OrbitHaarDeletion
noncomputable section

/-- Expected orbit size minus the expected number of increasing midpoint rows. -/
def score (N : ℕ) (U : Set UnitAddCircle) : ℝ :=
  N * volume.real U - (indices N).card * Λ U

def scores (N : ℕ) : Set ℝ := {v | ∃ U : Set UnitAddCircle, MeasurableSet U ∧ v=score N U}

def capacity (N : ℕ) : ℝ := sSup (scores N)

theorem mass_conventions_agree {U : Set UnitAddCircle} (hU : MeasurableSet U) :
    Λ U = volume.real (ArcMidpointMass.rows U) := by
  simpa only [Λ,triple,orbit,zero_nsmul,zero_add,one_nsmul] using
    ArcMidpointMass.slope_offset_mass hU

theorem score_le_roth (N : ℕ) {U : Set UnitAddCircle} (hU : MeasurableSet U) :
    score N U ≤ rothNumberNat N := circle_alteration N hU

/-- The lower witness has both its individual Haar masses certified explicitly. -/
theorem exists_lower_witness {N : ℕ} (hn : 0<N) :
    ∃ U : Set UnitAddCircle, MeasurableSet U ∧
      volume.real U = (rothNumberNat N:ℝ)/(4*N) ∧
      Λ U = (rothNumberNat N:ℝ)/(32*(N:ℝ)^2) ∧
      (31/128:ℝ)*rothNumberNat N ≤ score N U := by
  obtain ⟨U,hU,dens,mass,bound⟩ := ArcMidpointMass.roth_haar_witness N hn
  have count : (4:ℝ)*(indices N).card ≤ (N:ℝ)^2 := by exact_mod_cast four_card_indices_le N
  have conv := mass_conventions_agree hU
  refine ⟨U,hU,dens,conv.trans mass,?_⟩
  unfold score
  rw [conv]
  exact bound _ (by linarith)

/-- Uniform two-sided comparison, including positive intervals of length one or two. -/
theorem capacity_comparison {N : ℕ} (hn : 0<N) :
    (31/128:ℝ)*rothNumberNat N ≤ capacity N ∧ capacity N ≤ rothNumberNat N := by
  obtain ⟨U,hU,_,_,lower⟩ := exists_lower_witness hn
  have mem : score N U ∈ scores N := ⟨U,hU,rfl⟩
  have upper : ∀ v ∈ scores N, v ≤ (rothNumberNat N : ℝ) := by
    rintro _ ⟨E,hE,rfl⟩
    exact score_le_roth N hE
  exact ⟨lower.trans (le_csSup ⟨_,upper⟩ mem), csSup_le ⟨_,mem⟩ upper⟩

#print axioms exists_lower_witness
#print axioms capacity_comparison
end
end CircleMassVariational
