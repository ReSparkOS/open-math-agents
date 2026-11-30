import CubicSiftLocalWitnessAudit

/-! Nonvacuity of the success condition at the minimum gain. The two
endpoints below are singletons. The density-floor and energy conditions
of the published sifting lemma are separate conditions. -/

namespace CubicSiftSuccessAudit
noncomputable section
open scoped BigOperators Classical
open CubicSiftCyclicTransportAudit CubicSiftLocalAudit CubicSiftEndpointCostAudit
open CubicSiftLocalWitnessAudit

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem zero_correlation (E : Finset G) (hne : E.Nonempty) :
    R E 0 = 1/density E := by
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have count : overlap E 0 = E.card := by simp [overlap,pair]
  rw [R,count,density]
  field_simp

theorem zero_in_high (E : Finset G) (hne : E.Nonempty) (hsmall : density E ≤ 1/2) :
    (0 : G × ZMod 3) ∈ highShifts (fiber E) := by
  have hα : 0 < density E := div_pos (by exact_mod_cast hne.card_pos) (by positivity)
  have half : 2 ≤ 1/density E := (le_div_iff₀ hα).mpr (by linarith)
  have good : level ≤ R E 0 := (by norm_num [level] : level ≤ 2).trans
    (half.trans_eq (zero_correlation E hne).symm)
  rw [high_fiber]
  change ((0:G), (0:ZMod 3)) ∈ fiber (shifts E)
  simpa [shifts] using good

theorem singleton_success (E : Finset G) (hne : E.Nonempty) (hsmall : density E ≤ 1/2) :
    ({0} : Finset (G × ZMod 3)) ⊆ fiber (Finset.univ : Finset G) ∧
    success ({0} : Finset (G × ZMod 3)) {0} (highShifts (fiber E)) = 1 := by
  classical
  constructor
  · apply Finset.singleton_subset_iff.mpr
    change ((0:G),(0:ZMod 3)) ∈ fiber (Finset.univ : Finset G)
    simp
  · rw [success_count,Finset.singleton_product_singleton]
    simp
    apply Finset.card_eq_one.mpr
    refine ⟨(0,0),?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl,by simpa using zero_in_high E hne hsmall⟩

end
end CubicSiftSuccessAudit

#print axioms CubicSiftSuccessAudit.zero_correlation
#print axioms CubicSiftSuccessAudit.zero_in_high
#print axioms CubicSiftSuccessAudit.singleton_success
