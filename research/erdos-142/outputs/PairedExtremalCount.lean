import PerfectShiftDecomposition
import UniversalDigitCard

/-! Bounds for the actual integer extremum under perfect pairing, at any dilation. -/
namespace PairedExtremalCount
open scoped Pointwise
open SaturatedDigitSubstitution (scale separated cube)
open PerfectShiftDecomposition (alphabet bits paired)
noncomputable section

/-- Recover a finite set of centres without a finiteness assumption on the
factorization statement. The old window contains zero. -/
private theorem finite_centres {A U : Finset ℤ} {T : Set ℤ} {d : ℤ} (zero : 0∈U)
    (eqn : (A:Set ℤ)=T+scale d (U:Set ℤ)) :
    ∃ S : Finset ℤ, (S:Set ℤ)=T ∧ A.card≤S.card*U.card := by
  classical
  let S := A.filter (fun x => x∈T)
  have sub (t : ℤ) (ht : t∈T) : t∈A := by
    change t∈(A:Set ℤ)
    rw [eqn]
    exact ⟨t,ht,0,⟨0,zero,by ring⟩,by ring⟩
  have same : (S:Set ℤ)=T := by
    ext t
    change t∈A.filter (fun x => x∈T) ↔ t∈T
    rw [Finset.mem_filter]
    exact ⟨And.right,fun ht => ⟨sub t ht,ht⟩⟩
  let addr (p : (↥S) × (↥U)) : ℤ := (p.1:ℤ)+d*(p.2:ℤ)
  have includes : A⊆Finset.univ.image addr := by
    intro x hx
    change x∈(A:Set ℤ) at hx
    rw [eqn] at hx
    obtain ⟨t,ht,_,⟨u,hu,rfl⟩,rfl⟩ := hx
    have hs : t∈(S:Set ℤ) := same.symm ▸ ht
    exact Finset.mem_image.mpr ⟨(⟨t,hs⟩,⟨u,hu⟩),Finset.mem_univ _,rfl⟩
  refine ⟨S,same,(Finset.card_le_card includes).trans ?_⟩
  calc
    (Finset.univ.image addr).card ≤ (Finset.univ : Finset ((↥S) × (↥U))).card := Finset.card_image_le
    _ = S.card*U.card := by simp [Fintype.card_prod]

theorem alphabet_card_le (r : ℤ) (s : ℕ) : (alphabet r s).card≤2^s := by
  induction s with
  | zero => simp [alphabet]
  | succ s ih =>
    unfold alphabet
    calc
      _ ≤ (alphabet r s).card + ((alphabet r s).image (fun x => x+r^s)).card := Finset.card_union_le _ _
      _ ≤ (alphabet r s).card + (alphabet r s).card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2^(s+1) := by rw [pow_succ]; omega

theorem ternary_bound {A : Finset ℤ} {N M s : ℕ} {d : ℤ} (dp : 0<d)
    (size : 2*(M:ℤ)≤(3:ℤ)^s+1) (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) (ps : ∀ i<s, paired (A:Set ℤ) (d*3^i)) :
    A.card*rothNumberNat M≤2^s*rothNumberNat N := by
  obtain ⟨T,eqn,sep⟩ := PerfectShiftDecomposition.ternary_factor dp free ps
  obtain ⟨S,same,oldCard⟩ := finite_centres (SaturatedDigitSubstitution.cube_zero s) eqn
  have bound := SaturatedDigitSubstitution.ternary_roth (s:=s) (d:=d) S dp size free box
    (by rw [same,←eqn]) (by rwa [same])
  have uc : (cube s).card≤2^s := by
    simpa only [PerfectShiftDecomposition.alphabet_three] using alphabet_card_le 3 s
  calc
    A.card*rothNumberNat M ≤ (S.card*2^s)*rothNumberNat M :=
      Nat.mul_le_mul_right _ (oldCard.trans (Nat.mul_le_mul_left _ uc))
    _ = 2^s*(S.card*rothNumberNat M) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

theorem radix_bound {A V : Finset ℤ} {N s : ℕ} {r d H : ℤ} (radix : 1<r) (dp : 0<d)
    (ends : 0∈alphabet r s ∧ H∈alphabet r s)
    (vbox : ∀ v∈V, 0≤v ∧ v≤H) (vf : ThreeAPFree (V:Set ℤ))
    (cover : SaturatedDigitSubstitution.discrepancy (V:Set ℤ) ⊆
      SaturatedDigitSubstitution.discrepancy ((alphabet r s):Set ℤ))
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A, 0≤z ∧ z<N)
    (ps : ∀ i<s, paired (A:Set ℤ) (d*r^i)) :
    A.card*V.card≤2^s*rothNumberNat N := by
  obtain ⟨T,eqn,sep⟩ := PerfectShiftDecomposition.factor radix dp free ps
  change (A:Set ℤ)=T+scale d ((alphabet r s):Set ℤ) at eqn
  change separated T (scale d ((alphabet r s):Set ℤ)) at sep
  obtain ⟨S,same,oldCard⟩ := finite_centres ends.1 eqn
  have bound := UniversalDigitCard.generic_replacement_card S (alphabet r s) V dp ends vbox vf cover
    free box (by rw [same,←eqn]) (by rwa [same])
  calc
    A.card*V.card ≤ (S.card*2^s)*V.card :=
      Nat.mul_le_mul_right _ (oldCard.trans (Nat.mul_le_mul_left _ (alphabet_card_le r s)))
    _ = 2^s*(S.card*V.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

#print axioms ternary_bound
#print axioms radix_bound
end
end PairedExtremalCount

