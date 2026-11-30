import ShiftedCutHeadline

/-! Independent scope check. Both the density and the coefficient are expanded
here. The final two statements produce actual sets in both integer interval
conventions, with their ordinary integer midpoint condition. -/
namespace ShiftedCutAudit
open Filter Real
noncomputable section

theorem exact_claim :
    let θ : ℝ := 4823/18432+(43/768)*log (43/24)
    let c : ℝ := 2*sqrt (logb 2 (1/θ))
    2.656741<c ∧ c<2.656742 ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*(2:ℝ)^(-(c+ε)*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  ShiftedCutHeadline.shifted_cut_integer_bound

theorem explicit_claim : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.656742*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  ShiftedCutHeadline.explicit_integer_lower_bound

theorem explicit_sets : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, x<N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b) ∧
    (N:ℝ)*(2:ℝ)^(-2.656742*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_claim] with N h
  obtain ⟨S,hr,hc,hfree⟩ := addRothNumber_spec (Finset.range N)
  refine ⟨S,fun x hx => Finset.mem_range.mp (hr hx),?_,?_⟩
  · intro a ha b hb z hz he
    exact hfree ha hb hz (by simpa only [two_mul] using he)
  · rwa [hc, ← rothNumberNat_def]

theorem explicit_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b) ∧
    (N:ℝ)*(2:ℝ)^(-2.656742*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_sets] with N h
  obtain ⟨S,hr,hfree,hcard⟩ := h
  let next : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  refine ⟨S.map next,?_,?_,by simpa using hcard⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨Nat.succ_pos _,hr _ ht⟩
  · intro a ha b hb z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    change x.succ+w.succ=2*y.succ at he
    exact congrArg next (hfree x hx y hy w hw (by omega))

#print axioms exact_claim
#print axioms explicit_claim
#print axioms explicit_sets
#print axioms explicit_sets_one_to_N
end
end ShiftedCutAudit
