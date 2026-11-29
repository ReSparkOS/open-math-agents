import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! In a progression-free set, cell indices matching more than two thirds
of the same template form a progression-free set. The template may move
affinely with the index, provided each of its sites moves injectively. -/

namespace GridProfiles

private theorem common_site {α : Type*} [DecidableEq α]
    (T X Y Z : Finset α) (xT : X ⊆ T) (yT : Y ⊆ T) (zT : Z ⊆ T)
    (hx : 2*T.card < 3*X.card) (hy : 2*T.card < 3*Y.card)
    (hz : 2*T.card < 3*Z.card) : ∃ u, u ∈ X ∧ u ∈ Y ∧ u ∈ Z := by
  by_contra! no
  have cover : T ⊆ ((T \ X) ∪ (T \ Y)) ∪ (T \ Z) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_sdiff]
    specialize no u
    tauto
  have h₁ := Finset.card_le_card cover
  have h₂ := Finset.card_union_le ((T \ X) ∪ (T \ Y)) (T \ Z)
  have h₃ := Finset.card_union_le (T \ X) (T \ Y)
  have dx := Finset.card_sdiff_add_card_eq_card xT
  have dy := Finset.card_sdiff_add_card_eq_card yT
  have dz := Finset.card_sdiff_add_card_eq_card zT
  omega

section
variable {I U V : Type*} [AddMonoid I] [AddMonoid V] [DecidableEq U] [DecidableEq V]

def matchedSites (A : Finset V) (template : Finset U) (place : I → U → V) (i : I) : Finset U :=
  template.filter fun u => place i u ∈ A

theorem dense_matches_free (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (template : Finset U) (place : I → U → V)
    (inj : ∀ u ∈ template, Function.Injective (fun i => place i u))
    (mid : ∀ u ∈ template, ∀ i j k : I, i+k=j+j →
      place i u + place k u = place j u + place j u) :
    ThreeAPFree {i : I | 2*template.card < 3*(matchedSites A template place i).card} := by
  intro i hi j hj k hk eqn
  obtain ⟨u, ui, uj, uk⟩ := common_site template _ _ _
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _) hi hj hk
  have ⟨ut, ai⟩ := Finset.mem_filter.mp ui
  have aj := (Finset.mem_filter.mp uj).2
  have ak := (Finset.mem_filter.mp uk).2
  exact inj u ut (hA ai aj ak (mid u ut i j k eqn))
end

#print axioms dense_matches_free

/-! The two-thirds threshold is sharp. Each of three consecutive rows has
two of the columns 0, 1, 3, and the six points together are progression-free. -/
def thresholdExample : Finset (ℕ × ℕ) :=
  {(0,0), (0,1), (1,1), (1,3), (2,0), (2,3)}

theorem thresholdExample_free : ThreeAPFree (thresholdExample : Set (ℕ × ℕ)) := by
  intro p hp q hq r hr he
  exact (show ∀ x ∈ thresholdExample, ∀ y ∈ thresholdExample, ∀ z ∈ thresholdExample,
      x+z=y+y → x=y by decide) p hp q hq r hr he

def tile : Finset (ℕ × ℕ) := Finset.range 3 ×ˢ Finset.range 3
def edgeCenters : Finset (ℕ × ℕ) := {(0,1), (1,0), (1,2), (2,1)}

private def checkTile (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+z=y+y → x=y) →
    2*P.card ≤ 8 + (P ∩ edgeCenters).card

private instance (P : Finset (ℕ × ℕ)) : Decidable (checkTile P) := by
  unfold checkTile
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkAllTiles : ∀ P ∈ tile.powerset, checkTile P := by decide

theorem three_by_three_weight {P : Finset (ℕ × ℕ)} (hp : P ⊆ tile)
    (hf : ThreeAPFree (P : Set (ℕ × ℕ))) :
    2*P.card ≤ 8 + (P ∩ edgeCenters).card :=
  checkAllTiles P (Finset.mem_powerset.mpr hp) (fun _ hx _ hy _ hz he => hf hx hy hz he)

#print axioms three_by_three_weight

/-- Transfer a bound on three mutually compatible blocks to one step at
triple the side length. P assigns a set of offsets to each of the nine blocks.
For a progression-free global grid, a coarse progression and a progression
of local offsets in the same three blocks cannot occur together. -/
theorem mixed_block_bound (P : ℕ × ℕ → Finset (ℕ × ℕ)) (M H : ℕ) (hHM : H ≤ M)
    (hM : ∀ b ∈ tile, (P b).card ≤ M)
    (compatible : ∀ i ∈ tile, ∀ j ∈ tile, ∀ k ∈ tile,
      i+k=j+j → i≠j → ∀ x ∈ P i, ∀ y ∈ P j, ∀ z ∈ P k, x+z≠y+y)
    (hH : ∀ i ∈ tile, ∀ j ∈ tile, ∀ k ∈ tile,
      H < (P i).card → H < (P j).card → H < (P k).card →
      ∃ x ∈ P i, ∃ y ∈ P j, ∃ z ∈ P k, x+z=y+y) :
    ∑ b ∈ tile, (P b).card ≤ 6*M + 3*H := by
  let rich := tile.filter fun b => H < (P b).card
  have free : ThreeAPFree (rich : Set (ℕ × ℕ)) := by
    intro i hi j hj k hk e
    obtain ⟨it, ip⟩ := Finset.mem_filter.mp hi
    obtain ⟨jt, jp⟩ := Finset.mem_filter.mp hj
    obtain ⟨kt, kp⟩ := Finset.mem_filter.mp hk
    obtain ⟨x,hx,y,hy,z,hz,eqn⟩ := hH i it j jt k kt ip jp kp
    by_contra ne
    exact compatible i it j jt k kt e ne x hx y hy z hz eqn
  have localBound := three_by_three_weight (P := rich) (Finset.filter_subset _ _) free
  have edgeBound := Finset.card_le_card (Finset.inter_subset_right (s₁ := rich) (s₂ := edgeCenters))
  have ec : edgeCenters.card = 4 := by decide
  have nr : rich.card ≤ 6 := by omega
  calc
    ∑ b ∈ tile, (P b).card ≤ ∑ b ∈ tile, (H + if H < (P b).card then M-H else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      have := hM b hb
      split_ifs <;> omega
    _ = 9*H + rich.card * (M-H) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [rich, show tile.card=9 by decide]
    _ ≤ 9*H + 6*(M-H) := Nat.add_le_add_left (Nat.mul_le_mul_right _ nr) _
    _ = 6*M + 3*H := by omega

#print axioms mixed_block_bound
end GridProfiles
