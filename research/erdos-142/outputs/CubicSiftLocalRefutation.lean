import CubicSiftCyclicRefutation
import CubicSiftLocalBohrAudit
import CubicSiftLocalWitnessAudit

/-! Unconditional existence of an odd cyclic rank-one local obstruction to the
cubic endpoint-density budget. No hypotheses about unknown endpoint laws or
about the construction's sampled input are needed. -/

namespace CubicSiftLocalRefutation
open scoped BigOperators Classical
open CubicSiftCyclicTransportAudit CubicSiftLocalAudit CubicSiftLocalBohrAudit
open CubicSiftLocalWitnessAudit
open CubicSiftEndpointCostAudit
noncomputable section

variable {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]

def pullChar (e : H ≃+ G × ZMod 3) (inv : Bool) : AddChar H ℂ :=
  (character G inv).compAddMonoidHom e.toAddMonoidHom

private theorem bohr_eq_image (e : H ≃+ G × ZMod 3) (inv : Bool) (r : ℝ) :
    bohr {pullChar e inv} r = image e.symm (bohr {character G inv} r) := by
  ext x
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  rw [image_mem]
  simp [bohr,pullChar,AddChar.compAddMonoidHom_apply]

/-- The support tested in LocalOn is a regular rank-one Bohr set at radius
1/4 and at all smaller positive radii, for the original and inverse characters. -/
def RankOneWindow (e : H ≃+ G × ZMod 3) : Prop :=
  ∀ (inv : Bool) (r : ℝ), 0 < r → r ≤ 1/4 →
    bohr {pullChar e inv} r = image e.symm (fiber (Finset.univ : Finset G)) ∧
    RegularAt {pullChar e inv} r

theorem window (e : H ≃+ G × ZMod 3) : RankOneWindow e := by
  intro inv r h0 hr
  refine ⟨(bohr_eq_image e inv r).trans (by rw [bohr_fiber G inv h0.le (by linarith)]), ?_⟩
  have h := regular_dilates G inv h0.le hr
  unfold RegularAt at h ⊢
  simp only [Finset.card_singleton,bohr_eq_image,Finset.card_map] at h ⊢
  exact h

private theorem success_mono (A B S T : Finset H) (h : S ⊆ T) :
    success A B S ≤ success A B T := by
  rw [success_count,success_count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : (A ×ˢ B).filter (fun z => z.1-z.2 ∈ S) ⊆
      (A ×ˢ B).filter (fun z => z.1-z.2 ∈ T) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,h (Finset.mem_filter.mp hz).2⟩
  exact_mod_cast Finset.card_le_card sub

/-- Quantification over the gain, rather than only the minimum level. -/
def EveryGain (C : ℝ) (E : Finset G) (e : H ≃+ G × ZMod 3) : Prop :=
  let A := image e.symm (fiber E)
  ∀ (σ : ℝ), 1+1/(2:ℝ)^7 ≤ σ →
    ∀ (P T : Finset H) (j : ZMod 3),
      P ⊆ image e.symm (fiber (Finset.univ : Finset G)) →
      T ⊆ image e.symm ((Finset.univ : Finset G) ×ˢ {j}) →
      P.Nonempty → T.Nonempty →
      1-1/(2:ℝ)^12 ≤ success P T (Finset.univ.filter
        (fun z => 3*(1-1/(2:ℝ)^10)*σ ≤ R A z)) →
      j=0 ∧ C*(1+Real.log (1/density E))^3 <
        Real.log (2*((Fintype.card G:ℝ)/P.card))*Real.log (2*((Fintype.card G:ℝ)/T.card))

theorem all_gains {C : ℝ} (E : Finset G) (e : H ≃+ G × ZMod 3) (hw : LocalOn C E e) :
    EveryGain C E e := by
  intro σ hσ P T j hP hT pne tne hit
  apply hw.2 P T j hP hT pne tne
  apply hit.trans (success_mono _ _ _ _ ?_)
  intro z hz
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h := (Finset.mem_filter.mp hz).2
  dsimp [level]
  linarith

/-- For every proposed absolute cubic budget C, even below any prescribed
positive relative density, one odd cyclic ambient group has a proper index-three
regular support and an actual finite subset violating the budget for every
independently sampled pair of endpoints successful at the minimum gain. -/
theorem no_uniform_cubic_endpoint_budget (C δ : ℝ) (hc : 0 ≤ C) (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ h : Nat.Coprime (2*k+1) 3, ∃ E : Finset (ZMod (2*k+1)),
      E.Nonempty ∧ density E < δ ∧
      let e := (ZMod.chineseRemainder h).toAddEquiv
      RankOneWindow e ∧ LocalOn C E e ∧ EveryGain C E e := by
  obtain ⟨k,h,E,hw,small⟩ := CubicSiftCyclicRefutation.odd_cyclic_counterexample C δ hc hδ
  have hn := hw.1
  have local_result := local_on_equiv (ZMod.chineseRemainder h).toAddEquiv hw
  exact ⟨k,h,E,hn,small,window _,local_result,all_gains _ _ local_result⟩

#print axioms window
#print axioms all_gains
#print axioms no_uniform_cubic_endpoint_budget
end
end CubicSiftLocalRefutation
