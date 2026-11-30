import HorizonGateHeadline

/-! Independent application of the headline to ordinary finite sets in both interval conventions. -/
namespace HorizonGateAudit
open Filter Real
noncomputable section

theorem explicit_claim : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤ (rothNumberNat N:ℝ) :=
  HorizonGateHeadline.explicit_integer_lower_bound

theorem explicit_sets : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, x<N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_claim] with N h
  obtain ⟨S,hr,hc,hfree⟩ := addRothNumber_spec (Finset.range N)
  refine ⟨S,fun x hx => Finset.mem_range.mp (hr hx),?_,?_⟩
  · intro a ha b hb z hz he
    have ab : a=b := hfree ha hb hz (by simpa only [two_mul] using he)
    exact ⟨ab,by omega⟩
  · rwa [hc, ← rothNumberNat_def]

theorem explicit_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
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
    change x.succ+w.succ = 2*y.succ at he
    obtain ⟨xy,yw⟩ := hfree x hx y hy w hw (by omega)
    exact ⟨congrArg next xy,congrArg next yw⟩

theorem explicit_integer_sets_one_to_N : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℤ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N:ℤ)) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, a+z=2*b → a=b ∧ b=z) ∧
    (N:ℝ)*(2:ℝ)^(-2.6398037150075010*sqrt (logb 2 N)) ≤ (S.card:ℝ) := by
  filter_upwards [explicit_sets_one_to_N] with N h
  obtain ⟨S,hr,hfree,hcard⟩ := h
  let incl : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  refine ⟨S.map incl,?_,?_,by simpa using hcard⟩
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hk
    change (1:ℤ) ≤ (x:ℤ) ∧ (x:ℤ) ≤ N
    exact_mod_cast hr x hx
  · intro a ha b hb z hz he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    change (x:ℤ)+(w:ℤ)=2*(y:ℤ) at he
    have row : x+w=2*y := by exact_mod_cast he
    obtain ⟨xy,yw⟩ := hfree x hx y hy w hw row
    exact ⟨congrArg incl xy,congrArg incl yw⟩

#print axioms explicit_claim
#print axioms explicit_sets
#print axioms explicit_sets_one_to_N
#print axioms explicit_integer_sets_one_to_N
end
end HorizonGateAudit
