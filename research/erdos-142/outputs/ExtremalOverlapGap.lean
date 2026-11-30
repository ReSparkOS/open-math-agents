import PairedExtremalCount
import SmallSaturatedReplacements

/-! Exactly paired geometrical step lengths force a strict loss against the actual
integer Roth number, independently of the starting spacing and the interval length. -/
namespace ExtremalOverlapGap
open PerfectShiftDecomposition (paired alphabet)
open SmallSaturatedReplacements

def starts (A : Finset ℤ) (d : ℤ) : Finset ℤ := A.filter (fun x => x+d∈A)
def overlap (A : Finset ℤ) (d : ℤ) : ℕ := (starts A d).card

theorem paired_of_overlap {A : Finset ℤ} {d : ℤ} (dp : 0<d) (free : ThreeAPFree (A:Set ℤ))
    (large : A.card≤2*overlap A d) : paired (A:Set ℤ) d := by
  let S := starts A d
  let B := S.image (fun x => x+d)
  have dis : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro x hx hB
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_,xx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yy,yx⟩ := Finset.mem_filter.mp hy
    have h := free yy yx xx (by ring)
    omega
  have into : S∪B⊆A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hy).2
  have mass : (S∪B).card=2*overlap A d := by
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)]
    change S.card+S.card=2*S.card
    omega
  have eqn := Finset.eq_of_subset_of_card_le into (mass ▸ large)
  intro x hx
  have xin : x∈S∪B := eqn.symm ▸ hx
  rcases Finset.mem_union.mp xin with h | h
  · exact Or.inl (Finset.mem_filter.mp h).2
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (by simpa using (Finset.mem_filter.mp hy).1)

private theorem cover_of_span {U V : Finset ℤ} {H : ℤ}
    (span : SaturatedDigitSubstitution.discrepancy (U:Set ℤ)=Set.Icc (-(2*H)) (2*H))
    (bounds : ∀ x∈V, 0≤x ∧ x≤H) :
    SaturatedDigitSubstitution.discrepancy (V:Set ℤ)⊆SaturatedDigitSubstitution.discrepancy (U:Set ℤ) := by
  rintro _ ⟨x,hx,y,hy,z,hz,rfl⟩
  rw [span]
  exact ⟨by linarith [(bounds x hx).1,(bounds y hy).2,(bounds z hz).1],
         by linarith [(bounds x hx).2,(bounds y hy).1,(bounds z hz).2]⟩

theorem five_ratio {A : Finset ℤ} {N : ℕ} {d : ℤ} (dp : 0<d)
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A,0≤z ∧ z<N)
    (large : ∀ i<3, A.card≤2*overlap A (d*5^i)) :
    13*A.card≤8*rothNumberNat N := by
  have iden : alphabet 5 3=source5 := by decide +kernel
  have vb : ∀ v∈replacement5,0≤v ∧ v≤31 := by decide +kernel
  have cov := cover_of_span five_discrepancy vb
  rw [←iden] at cov
  have h := PairedExtremalCount.radix_bound (s:=3) (r:=5) (H:=31) (by norm_num) dp
    (by decide +kernel) vb five_free cov free box
    (fun i hi => paired_of_overlap (by positivity) free (large _ hi))
  rw [alphabet_sizes.2.1] at h
  omega

theorem four_ratio {A : Finset ℤ} {N : ℕ} {d : ℤ} (dp : 0<d)
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A,0≤z ∧ z<N)
    (large : ∀ i<3, A.card≤2*overlap A (d*4^i)) :
    9*A.card≤8*rothNumberNat N := by
  have iden : alphabet 4 3=source4 := by decide +kernel
  have vb : ∀ v∈replacement4,0≤v ∧ v≤21 := by decide +kernel
  have cov := cover_of_span four_discrepancy vb
  rw [←iden] at cov
  have h := PairedExtremalCount.radix_bound (s:=3) (r:=4) (H:=21) (by norm_num) dp
    (by decide +kernel) vb four_free cov free box
    (fun i hi => paired_of_overlap (by positivity) free (large _ hi))
  rw [alphabet_sizes.2.2.2] at h
  omega

theorem maximum_misses_one {A : Finset ℤ} {N : ℕ} {d : ℤ} (dp : 0<d)
    (free : ThreeAPFree (A:Set ℤ)) (box : ∀ z∈A, 0≤z ∧ z<N)
    (maximal : A.card=rothNumberNat N) (nonempty : 0<A.card) :
    ∃ i<3, 2*overlap A (d*5^i)<A.card := by
  by_contra h
  push Not at h
  have loss := five_ratio dp free box h
  omega

#print axioms paired_of_overlap
#print axioms five_ratio
#print axioms four_ratio
#print axioms maximum_misses_one
end ExtremalOverlapGap

