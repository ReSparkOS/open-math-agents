import CubicSiftCyclicTransportAudit
import CubicSiftCrtWitnessAudit
import CubicSiftRoundedInputAudit

/-! Unconditional integer cyclic counterexamples to the cubic model
endpoint cost. Both the input and all possible endpoints are actual finsets. -/

namespace CubicSiftCyclicRefutation
open scoped BigOperators Classical
open CubicSiftCyclicTransportAudit CubicSiftProductMomentAudit CubicSiftEndpointCostAudit
open CubicSiftRoundingScaleAudit
noncomputable section

private lemma small_density {m : ℝ} (hm : 0 < m) : s m + ε m ≤ 2/m := by
  have base : Real.exp (-100*m) ≤ 1/m := by
    rw [show -100*m = -(100*m) by ring, Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hm (by linarith [Real.add_one_le_exp (100*m)])
  have point : Real.exp (-500*m) ≤ Real.exp (-100*m) := Real.exp_le_exp.mpr (by linarith)
  unfold s ε
  linarith [show 2/m = 1/m + 1/m by ring]

private theorem density_le_one {G : Type*} [Fintype G] [AddCommGroup G] (E : Finset G) :
    CubicSiftCyclicTransportAudit.density E ≤ 1 := by
  unfold CubicSiftCyclicTransportAudit.density
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Finset.card_le_univ E

/-- The single finite set from Bernoulli rounding defeats all endpoint pairs.
The bound is uniform in the odd moduli of the coordinates. -/
theorem product_witness {C : ℝ} (hc : 0 ≤ C) (m : ℕ) (hm : 2^30 ≤ m)
    (large : 2^40 * 102^3 * C ≤ (m:ℝ)) (p : Fin (m^3) → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 11 ≤ p i) (odd : ∀ i, Odd (p i)) :
    ∃ E : Finset (Group p), Witness C E ∧ CubicSiftCyclicTransportAudit.density E ≤ 2/(m:ℝ) := by
  obtain ⟨E,hE,lo,hi,hu,rows,profile⟩ := CubicSiftRoundedInputAudit.rounded_input m hm p hp odd
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let α := CubicSiftCyclicTransportAudit.density E
  have ha : 0 < α := by
    dsimp [α,CubicSiftCyclicTransportAudit.density]
    exact div_pos (by exact_mod_cast hE.card_pos) (by positivity)
  have ha' : α ≤ 1 := density_le_one E
  have hu0 : 0 ≤ 1+Real.log (1/α) := by
    linarith [Real.log_nonneg ((one_le_div ha).mpr ha')]
  change 1+Real.log (1/α) ≤ 102*(m:ℝ) at hu
  refine ⟨E,⟨hE,rows,?_⟩,hi.trans (small_density hm0)⟩
  intro A B hA hB hs
  have paid := successful_endpoint_cost m hm p hp A B (shifts E) hA hB
    (fun t ht hne => profile t hne (Finset.mem_filter.mp ht).2) hs
  calc
    _ ≤ C*(102*(m:ℝ))^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 3) hc
    _ ≤ (1/2^40:ℝ)*(m:ℝ)^4 := by
      have h := mul_le_mul_of_nonneg_right large (pow_nonneg hm0.le 3)
      norm_num1 at h ⊢
      linarith only [h]
    _ < _ := paid

/-- For every proposed budget C and every positive density cutoff there is a
finite subset of an odd cyclic group below that cutoff for which every
successful pair violates the C-cubic endpoint bound. -/
theorem odd_cyclic_counterexample (C δ : ℝ) (hc : 0 ≤ C) (hδ : 0 < δ) :
    ∃ k : ℕ, Nat.Coprime (2*k+1) 3 ∧ ∃ E : Finset (ZMod (2*k+1)), Witness C E ∧
      CubicSiftCyclicTransportAudit.density E < δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2^30:ℝ) (max (2^40*102^3*C) (2/δ)))
  have h₁ := (le_max_left _ _).trans_lt hm
  have hbase := (le_max_right _ _).trans_lt hm
  have h₂ := (le_max_left _ _).trans_lt hbase
  have h₃ := (le_max_right _ _).trans_lt hbase
  have hm' : 2^30 ≤ m := by exact_mod_cast h₁.le
  obtain ⟨q,inject,sites⟩ := CubicSiftCrtWitnessAudit.prime_supply (m^3)
  have hp (i) := (sites i).1
  have hb (i) := (sites i).2.1
  have ho (i) := (hp i).odd_of_ne_two (by have := hb i; omega)
  let _ : ∀ i, NeZero (q i) := fun i => ⟨(hp i).ne_zero⟩
  obtain ⟨A,hW,hs⟩ := product_witness hc m hm' h₂.le q hb ho
  obtain ⟨k,hk⟩ := CubicSiftCrtWitnessAudit.product_odd q hp hb
  let e : Group q ≃+ ZMod (2*k+1) := (CubicSiftCrtWitnessAudit.crt_ring q inject hp).symm.toAddEquiv.trans
    ((ZMod.ringEquivCongr hk).toAddEquiv)
  have coprime : Nat.Coprime (2*k+1) 3 := by
    rw [← hk]
    exact (Nat.coprime_prod_left_iff.mpr (fun i _ => (sites i).2.2.symm))
  refine ⟨k,coprime,image e A,transport e hW,?_⟩
  rw [density_image]
  apply hs.trans_lt
  have hm0 : (0:ℝ) < m := by linarith
  apply (div_lt_iff₀ hm0).mpr
  linarith [(div_lt_iff₀ hδ).mp h₃]

#print axioms product_witness
#print axioms odd_cyclic_counterexample
end
end CubicSiftCyclicRefutation
