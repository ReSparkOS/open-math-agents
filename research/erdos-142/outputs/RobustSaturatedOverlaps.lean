import AlternatingCapPaths
import SmallSaturatedReplacements

/-! Counts of complete squares and cubes in a finite integer progression-free set
from the numbers of vertices missing a neighbor in their respective directions. -/
namespace RobustSaturatedOverlaps
open AlternatingCapPaths
open SaturatedDigitSubstitution
open SmallSaturatedReplacements
open scoped Pointwise

def lower (A : Finset ℤ) (d : ℤ) := A.filter (fun x => x+d∈A)
def upper (A : Finset ℤ) (d : ℤ) := (lower A d).image (fun x => x+d)
def missing (A : Finset ℤ) (d : ℤ) := A \ (lower A d ∪ upper A d)
private def mate (A : Finset ℤ) (d x : ℤ) := if x+d∈A then x+d else x-d

@[simp] theorem mem_lower {A : Finset ℤ} {d x : ℤ} :
    x∈lower A d ↔ x∈A ∧ x+d∈A := Finset.mem_filter

@[simp] theorem mem_upper {A : Finset ℤ} {d x : ℤ} :
    x∈upper A d ↔ x∈A ∧ x-d∈A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    simpa using And.intro (mem_lower.mp hy).2 (mem_lower.mp hy).1
  · rintro ⟨hx,hy⟩
    exact Finset.mem_image.mpr ⟨x-d,mem_lower.mpr ⟨hy,by simpa using hx⟩,by simp⟩

@[simp] theorem mem_missing {A : Finset ℤ} {d x : ℤ} :
    x∈missing A d ↔ x∈A ∧ x+d∉A ∧ x-d∉A := by
  simp only [missing,Finset.mem_sdiff,Finset.mem_union,mem_lower,mem_upper]; tauto

theorem count_missing {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d : ℤ} (dp : 0<d) :
    2*(lower A d).card+(missing A d).card=A.card := by
  have dis : Disjoint (lower A d) (upper A d) := by
    apply Finset.disjoint_left.mpr
    intro x lo hi
    have h := free (mem_upper.mp hi).2 (mem_lower.mp lo).1 (mem_lower.mp lo).2 (by ring)
    omega
  have up : (upper A d).card=(lower A d).card := Finset.card_image_of_injective _ (fun x y h => by omega)
  have sub : lower A d ∪ upper A d ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (mem_lower.mp h).1
    · exact (mem_upper.mp h).1
  have known := Finset.card_le_card sub
  have rem := Finset.card_sdiff_of_subset sub
  rw [Finset.card_union_of_disjoint dis,up] at known rem
  change 2*(lower A d).card+(A \ (lower A d ∪ upper A d)).card=A.card
  omega

private theorem mate_step (A : Finset ℤ) (d x : ℤ) : step d x (mate A d x) := by
  by_cases h : x+d∈A <;> simp [mate,h,step]

private theorem step_rev {d x y : ℤ} (h : step d x y) : step d y x := by
  rcases h with h|h <;> unfold step <;> omega

private theorem mate_mem {A : Finset ℤ} {d x : ℤ} (hx : x∈A) (h : x∉missing A d) :
    mate A d x∈A := by
  by_cases hp : x+d∈A
  · simp [mate,hp]
  · have hn : x-d∈A := by by_contra e; exact h (mem_missing.mpr ⟨hx,hp,e⟩)
    simpa [mate,hp] using hn

private theorem mate_of_step {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d x y : ℤ}
    (dp : 0<d) (hx : x∈A) (hy : y∈A) (st : step d x y) : mate A d x=y := by
  rcases st with rfl|rfl
  · simp [mate,hy]
  · have hp : x+d∉A := by
      intro hp
      have hh := free hy hx hp (by ring)
      omega
    simp [mate,hp]

private theorem covered {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d e : ℤ}
    (dp : 0<d) (ep : 0<e) (ne : d≠e) {x : ℤ} (hx : x∈A)
    (xd : x∉missing A d) (xe : x∉missing A e)
    (od : x∉(missing A e).image (mate A d)) (oe : x∉(missing A d).image (mate A e)) :
    x∈((lower (lower A d) e).biUnion (fun t => corners t e d)) := by
  let y := mate A d x
  let z := mate A e x
  have hy : y∈A := mate_mem hx xd
  have hz : z∈A := mate_mem hx xe
  have sy : step d x y := mate_step A d x
  have sz : step e x z := mate_step A e x
  have yy : y∉missing A e := by
    intro m
    exact od (Finset.mem_image.mpr ⟨y,m,mate_of_step free dp hy hx (step_rev sy)⟩)
  have zz : z∉missing A d := by
    intro m
    exact oe (Finset.mem_image.mpr ⟨z,m,mate_of_step free ep hz hx (step_rev sz)⟩)
  obtain ⟨t,ht,_,eq⟩ := cap_consecutive_square free ep dp ne.symm
    (mate_mem hy yy) hy hx hz (mate_mem hz zz)
    (step_rev (mate_step A e y)) (step_rev sy) sz (mate_step A d z)
  apply Finset.mem_biUnion.mpr
  have hm (q : ℤ) (hq : q∈corners t e d) : q∈A := ht hq
  refine ⟨t,mem_lower.mpr ⟨mem_lower.mpr ⟨hm _ (by simp [corners,four]),
    hm _ (by simp [corners,four])⟩,
    mem_lower.mpr ⟨hm _ (by simp [corners,four]),hm _ (by simp [corners,four])⟩⟩,?_⟩
  rcases eq with eq|eq <;> rw [←eq] <;> simp [four]

theorem two_shift {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d e : ℤ}
    (dp : 0<d) (ep : 0<e) (ne : d≠e) :
    A.card≤4*(lower (lower A d) e).card+2*((missing A d).card+(missing A e).card) := by
  let Q := lower (lower A d) e
  let S := Q.biUnion (fun t => corners t e d)
  let D := missing A d
  let E := missing A e
  let D' := D.image (mate A e)
  let E' := E.image (mate A d)
  have sub : A⊆S ∪ D ∪ E ∪ D' ∪ E' := by
    intro x hx
    simp only [Finset.mem_union]
    by_cases hd : x∈D
    · tauto
    by_cases he : x∈E
    · tauto
    by_cases hd' : x∈D'
    · tauto
    by_cases he' : x∈E'
    · tauto
    have hs : x∈S := covered free dp ep ne hx hd he he' hd'
    tauto
  have cs : S.card≤Q.card*4 := Finset.card_biUnion_le_card_mul _ _ _ (fun t _ =>
    (corners_card (t:=t) ep dp ne.symm).le)
  have cd : D'.card≤D.card := Finset.card_image_le
  have ce : E'.card≤E.card := Finset.card_image_le
  have v1 := Finset.card_union_le S D
  have v2 := Finset.card_union_le (S∪D) E
  have v3 := Finset.card_union_le (S∪D∪E) D'
  have v4 := Finset.card_union_le (S∪D∪E∪D') E'
  have v5 := Finset.card_le_card sub
  change A.card≤4*Q.card+2*(D.card+E.card)
  omega

theorem lower_free {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) (d : ℤ) :
    ThreeAPFree (lower A d:Set ℤ) := by
  intro x hx y hy z hz h
  exact free (mem_lower.mp hx).1 (mem_lower.mp hy).1 (mem_lower.mp hz).1 h

theorem lower_comm (A : Finset ℤ) (d e : ℤ) : lower (lower A d) e=lower (lower A e) d := by
  ext x
  simp only [mem_lower,add_right_comm x e d]
  tauto

theorem three_shift {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d e f : ℤ}
    (dp : 0<d) (ep : 0<e) (fp : 0<f) (de : d≠e) (df : d≠f) (ef : e≠f) :
    A.card≤8*(lower (lower (lower A d) e) f).card+
      4*((missing A d).card+(missing A e).card+(missing A f).card)+(missing A d).card := by
  have h0 := count_missing free dp
  have h1 := count_missing (lower_free free d) ep
  have h2 := count_missing (lower_free free d) fp
  have h3 := two_shift free dp ep de
  have h4 := two_shift free dp fp df
  have h5 := two_shift (lower_free free d) ep fp ef
  omega

def centers5 (A : Finset ℤ) (d : ℤ) := lower (lower (lower A d) (5*d)) (25*d)

private theorem center_contains {A : Finset ℤ} {t d u : ℤ} (ht : t∈centers5 A d)
    (hu : u∈source5) : t+d*u∈A := by
  simp only [centers5,mem_lower] at ht
  obtain ⟨⟨⟨h0,h1⟩,h5,h6⟩,⟨h25,h26⟩,h30,h31⟩ := ht
  simp only [source5,cube3,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> ring_nf at * <;> assumption

private theorem full_cube_separated {A : Finset ℤ} (free : ThreeAPFree (A:Set ℤ)) {d : ℤ}
    (dp : 0<d) : separated (centers5 A d:Set ℤ) (scale d (source5:Set ℤ)) := by
  have hits : ∀ u∈source5, ∀ v∈source5, u≠v →
      ∃ p∈source5, ∃ q∈source5, ∃ r∈source5, p≠q ∧ p+r+(u-v)=q+q := by decide +kernel
  rintro t ht s hs _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ eq
  by_cases uv : u=v
  · rw [uv] at eq
    omega
  obtain ⟨p,hp,q,hq,r,hr,pq,row⟩ := hits u hu v hv uv
  have f := free (center_contains ht hp) (center_contains ht hq) (center_contains hs hr)
    (show (t+d*p)+(s+d*r)=(t+d*q)+(t+d*q) by linear_combination d*row-eq)
  exact (pq (mul_left_cancel₀ dp.ne' (add_left_cancel f))).elim

/-- All full cubes can be replaced simultaneously, even with partially paired
points elsewhere in A. -/
theorem replace_all_cubes {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) {d : ℤ} (dp : 0<d) : (centers5 A d).card*13≤rothNumberNat N := by
  apply five_roth _ dp free box _ (full_cube_separated free dp)
  rintro _ ⟨t,ht,_,⟨u,hu,rfl⟩,rfl⟩
  exact center_contains ht hu

/-- Universal near-maximizer inequality, written without cardinal subtraction. -/
theorem near_maximizer {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) {d : ℤ} (dp : 0<d) :
    13*A.card ≤ 8*rothNumberNat N +
      52*((missing A d).card+(missing A (5*d)).card+(missing A (25*d)).card) +
      13*min (missing A d).card (min (missing A (5*d)).card (missing A (25*d)).card) := by
  have h1 := three_shift free dp (e:=5*d) (f:=25*d) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h2 := three_shift free (d:=5*d) (by omega) (e:=d) (f:=25*d) dp (by omega)
    (by omega) (by omega) (by omega)
  have h3 := three_shift free (d:=25*d) (by omega) (e:=d) (f:=5*d) dp (by omega)
    (by omega) (by omega) (by omega)
  rw [lower_comm A (5*d) d] at h2
  rw [lower_comm A (25*d) d,lower_comm (lower A d) (25*d) (5*d)] at h3
  have h4 := replace_all_cubes free box dp
  unfold centers5 at h4
  omega

/-- The overlap gap degrades linearly with the difference from the maximum. -/
theorem near_overlap_gap {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) {d : ℤ} (dp : 0<d) :
    169*min (lower A d).card (min (lower A (5*d)).card (lower A (25*d)).card) ≤
      78*A.card+4*rothNumberNat N := by
  have num := near_maximizer free box dp
  have h1 := count_missing free dp
  have h2 := count_missing free (d:=5*d) (by omega)
  have h3 := count_missing free (d:=25*d) (by omega)
  omega

/-- In an exact largest ordinary integer cap at least one of three steps
has overlap at most 82/169 of its cardinality. -/
theorem max_overlap_gap {A : Finset ℤ} {N : ℕ} (free : ThreeAPFree (A:Set ℤ))
    (box : ∀ z∈A, 0≤z ∧ z<N) (maximal : A.card=rothNumberNat N) {d : ℤ} (dp : 0<d) :
    169*(lower A d).card≤82*A.card ∨ 169*(lower A (5*d)).card≤82*A.card ∨
      169*(lower A (25*d)).card≤82*A.card := by
  have h := near_overlap_gap free box dp
  rw [←maximal] at h
  omega

#print axioms count_missing
#print axioms two_shift
#print axioms three_shift
#print axioms replace_all_cubes
#print axioms near_maximizer
#print axioms near_overlap_gap
#print axioms max_overlap_gap
end RobustSaturatedOverlaps
