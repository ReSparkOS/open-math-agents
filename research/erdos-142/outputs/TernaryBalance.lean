import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Splitting by the least ternary digit retains the two carry equations.
The maximum balanced fiber size controls the true interval density loss
within a factor of three in both directions. -/

namespace TernaryBalance

abbrev Fibers := Fin 3 → Finset ℕ

def Shifted (F : Fibers) : Prop :=
  ∀ a ∈ F 0, ∀ b ∈ F 1, ∀ c ∈ F 2,
    b+c+1 ≠ 2*a ∧ a+c ≠ 2*b ∧ a+b ≠ 2*c+1

def encode (i : Fin 3) (x : ℕ) : ℕ := 3*x + i.val

def glue (F : Fibers) : Finset ℕ :=
  Finset.univ.biUnion fun i => (F i).image (encode i)

private theorem member {F : Fibers} (i : Fin 3) {x : ℕ} (hx : x ∈ F i) :
    encode i x ∈ glue F := Finset.mem_biUnion.mpr
  ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩

private theorem encode_inj (i : Fin 3) : Function.Injective (encode i) := by
  intro a b h
  unfold encode at h
  omega

private theorem mem_glue {F : Fibers} {n : ℕ} (hn : n ∈ glue F) :
    ∃ i x, x ∈ F i ∧ encode i x = n := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hi
  exact ⟨i,x,hx,he⟩

theorem glue_card (F : Fibers) :
    (glue F).card = (F 0).card + (F 1).card + (F 2).card := by
  unfold glue
  rw [Finset.card_biUnion]
  · simp [Finset.card_image_of_injective, encode_inj, Fin.sum_univ_three, Nat.add_assoc]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro _ ha hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hb
    apply hij
    apply Fin.ext
    unfold encode at he
    omega

theorem glue_free_iff (F : Fibers) :
    ThreeAPFree (glue F : Set ℕ) ↔
      (∀ i, ThreeAPFree (F i : Set ℕ)) ∧ Shifted F := by
  constructor
  · intro hF
    constructor
    · intro i a ha b hb c hc he
      apply encode_inj i
      apply hF (member i ha) (member i hb) (member i hc)
      unfold encode
      omega
    · intro a ha b hb c hc
      have h0 := @hF (encode 1 b) (member 1 hb) (encode 0 a) (member 0 ha)
        (encode 2 c) (member 2 hc)
      have h1 := @hF (encode 0 a) (member 0 ha) (encode 1 b) (member 1 hb)
        (encode 2 c) (member 2 hc)
      have h2 := @hF (encode 0 a) (member 0 ha) (encode 2 c) (member 2 hc)
        (encode 1 b) (member 1 hb)
      norm_num [encode] at h0 h1 h2
      omega
  · rintro ⟨each, h⟩ p hp q hq r hr he
    obtain ⟨i,a,ha,rfl⟩ := mem_glue hp
    obtain ⟨j,b,hb,rfl⟩ := mem_glue hq
    obtain ⟨k,c,hc,rfl⟩ := mem_glue hr
    have vals : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
    rcases vals i with rfl|rfl|rfl <;> rcases vals j with rfl|rfl|rfl <;>
      rcases vals k with rfl|rfl|rfl
    all_goals simp only [encode, show (0 : Fin 3).val = 0 by rfl,
      show (1 : Fin 3).val = 1 by rfl, show (2 : Fin 3).val = 2 by rfl] at he ⊢
    all_goals first
      | omega
      | have ab : a=b := each _ ha hb hc (by omega); omega
      | solve
        | have e := h _ ha _ hb _ hc; omega
        | have e := h _ ha _ hc _ hb; omega
        | have e := h _ hb _ ha _ hc; omega
        | have e := h _ hb _ hc _ ha; omega
        | have e := h _ hc _ ha _ hb; omega
        | have e := h _ hc _ hb _ ha; omega

def HasBalance (L t : ℕ) : Prop :=
  ∃ F : Fibers, (∀ i, F i ⊆ Finset.range L ∧ ThreeAPFree (F i : Set ℕ) ∧ t ≤ (F i).card)
    ∧ Shifted F

noncomputable def balance (L : ℕ) := by
  classical
  exact Nat.findGreatest (HasBalance L) (rothNumberNat L)

private def splitAt (L : ℕ) (A : Finset ℕ) (i : Fin 3) :=
  (Finset.range L).filter fun x => encode i x ∈ A

private theorem reconstruct {L : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range (3*L)) :
    glue (splitAt L A) = A := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,x,hx,rfl⟩ := mem_glue hn
    exact (Finset.mem_filter.mp hx).2
  · intro hn
    let i : Fin 3 := ⟨n%3, by omega⟩
    have he : encode i (n/3) = n := Nat.div_add_mod n 3
    have bound := Finset.mem_range.mp (hA hn)
    have hx : n/3 ∈ splitAt L A i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he.symm ▸ hn⟩
    exact he ▸ member i hx

theorem interval_sandwich (L : ℕ) :
    3*balance L ≤ rothNumberNat (3*L) ∧
    rothNumberNat (3*L) ≤ 2*rothNumberNat L + balance L := by
  classical
  constructor
  · by_cases hz : balance L = 0
    · simp [hz]
    have positive : HasBalance L (balance L) := (Nat.findGreatest_eq_iff.mp
      (show Nat.findGreatest (HasBalance L) (rothNumberNat L) = balance L from rfl)).2.1 hz
    obtain ⟨F,inside,shift⟩ := positive
    have free := (glue_free_iff F).2 ⟨fun i => (inside i).2.1, shift⟩
    have sub : glue F ⊆ Finset.range (3*L) := by
      intro n hn
      obtain ⟨i,x,hx,rfl⟩ := mem_glue hn
      have := Finset.mem_range.mp ((inside i).1 hx)
      apply Finset.mem_range.mpr
      unfold encode
      omega
    have large := free.le_addRothNumber sub
    change (glue F).card ≤ rothNumberNat (3*L) at large
    rw [glue_card] at large
    have c0 := (inside 0).2.2
    have c1 := (inside 1).2.2
    have c2 := (inside 2).2.2
    omega
  · obtain ⟨A,hA,size,free⟩ := rothNumberNat_spec (3*L)
    let F := splitAt L A
    have eqn : glue F = A := reconstruct hA
    have parts := (glue_free_iff F).1 (eqn.symm ▸ free)
    have sub (i : Fin 3) : F i ⊆ Finset.range L := Finset.filter_subset _ _
    have cap (i : Fin 3) : (F i).card ≤ rothNumberNat L :=
      (parts.1 i).le_addRothNumber (sub i)
    let t := min (F 0).card (min (F 1).card (F 2).card)
    have ht (i : Fin 3) : t ≤ (F i).card := by fin_cases i <;> simp [t]
    have feasible : HasBalance L t := ⟨F,fun i => ⟨sub i,parts.1 i,ht i⟩,parts.2⟩
    have best : t ≤ balance L := Nat.le_findGreatest ((ht 0).trans (cap 0)) feasible
    have counts := glue_card F
    rw [eqn,size] at counts
    have c0 := cap 0
    have c1 := cap 1
    have c2 := cap 2
    dsimp only [t] at best
    omega

#print axioms interval_sandwich
end TernaryBalance
