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

abbrev Point := ℕ × ℕ

def square (L : ℕ) : Finset Point := Finset.range L ×ˢ Finset.range L

noncomputable def gridMaximum (L : ℕ) : ℕ := addRothNumber (square L)

def Layer (L : ℕ) (X : Finset Point) : Prop := X ⊆ square L ∧ ThreeAPFree (X : Set Point)

def Separated (X Y Z : Finset Point) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x+z ≠ y+y

def HasLayers (L t : ℕ) : Prop :=
  ∃ X Y Z : Finset Point, Layer L X ∧ Layer L Y ∧ Layer L Z ∧
    t ≤ X.card ∧ t ≤ Y.card ∧ t ≤ Z.card ∧ Separated X Y Z

noncomputable def mixedMaximum (L : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (HasLayers L) (gridMaximum L)

private def placeAt (L : ℕ) (b u : Point) : Point := (L*b.1+u.1, L*b.2+u.2)

private def blockOf (L : ℕ) (p : Point) : Point := (p.1/L, p.2/L)

private theorem block_place {L : ℕ} (hL : 0<L) (b u : Point) (hu : u ∈ square L) :
    blockOf L (placeAt L b u) = b := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
  have u₁ := Finset.mem_range.mp h₁
  have u₂ := Finset.mem_range.mp h₂
  apply Prod.ext <;> simp [blockOf, placeAt, Nat.mul_add_div hL,
    Nat.div_eq_of_lt u₁, Nat.div_eq_of_lt u₂]

private theorem place_midpoint (L : ℕ) {i j k x y z : Point}
    (ei : i+k=j+j) (ex : x+z=y+y) :
    placeAt L i x + placeAt L k z = placeAt L j y + placeAt L j y := by
  obtain ⟨ei₁,ei₂⟩ := Prod.ext_iff.mp ei
  obtain ⟨ex₁,ex₂⟩ := Prod.ext_iff.mp ex
  apply Prod.ext
  · change L*i.1+x.1+(L*k.1+z.1)=L*j.1+y.1+(L*j.1+y.1)
    change i.1+k.1=j.1+j.1 at ei₁
    change x.1+z.1=y.1+y.1 at ex₁
    linear_combination L*ei₁ + ex₁
  · change L*i.2+x.2+(L*k.2+z.2)=L*j.2+y.2+(L*j.2+y.2)
    change i.2+k.2=j.2+j.2 at ei₂
    change x.2+z.2=y.2+y.2 at ex₂
    linear_combination L*ei₂ + ex₂

/-- G(3L) ≤ 6G(L)+3H(L) for the actual two finite extremal functions. -/
theorem grid_mixed_recurrence {L : ℕ} (hL : 0 < L) :
    gridMaximum (3*L) ≤ 6*gridMaximum L + 3*mixedMaximum L := by
  classical
  obtain ⟨A, hA, cardA, freeA⟩ := addRothNumber_spec (square (3*L))
  let P (b : Point) := (square L).filter fun u => placeAt L b u ∈ A
  have layer (b : Point) : Layer L (P b) := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro x hx y hy z hz e
    have eqn := freeA (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (Finset.mem_filter.mp hz).2 (place_midpoint L (i:=b) (j:=b) (k:=b) rfl e)
    apply Prod.ext
    · simpa [placeAt] using congrArg Prod.fst eqn
    · simpa [placeAt] using congrArg Prod.snd eqn
  have cap (b : Point) : (P b).card ≤ gridMaximum L :=
    (layer b).2.le_addRothNumber (layer b).1
  have cover : A ⊆ tile.biUnion (fun b => (P b).image (placeAt L b)) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hA hp)
    have blockMem : blockOf L p ∈ tile := by
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (Finset.mem_range.mp h₁)),
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (Finset.mem_range.mp h₂))⟩
    let u : Point := (p.1%L, p.2%L)
    have hu : u ∈ square L := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hL), Finset.mem_range.mpr (Nat.mod_lt _ hL)⟩
    have recover : placeAt L (blockOf L p) u = p := Prod.ext
      (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)
    exact Finset.mem_biUnion.mpr ⟨_, blockMem, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, recover.symm ▸ hp⟩, recover⟩⟩
  calc
    gridMaximum (3*L) = A.card := cardA.symm
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ tile, (P b).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ _ := by
      apply mixed_block_bound P _ _ (Nat.findGreatest_le _) (fun b _ => cap b)
      · intro i _ j _ k _ ei ne x hx y hy z hz ex
        have eqn := freeA (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          (Finset.mem_filter.mp hz).2 (place_midpoint L ei ex)
        apply ne
        simpa only [block_place hL i x ((layer i).1 hx), block_place hL j y ((layer j).1 hy)]
          using congrArg (blockOf L) eqn
      · intro i _ j _ k _ hi hj hk
        by_contra! no
        let t := mixedMaximum L + 1
        have ht : t ≤ gridMaximum L := hi.trans_le (cap i)
        have layers : HasLayers L t :=
          ⟨_,_,_,layer i,layer j,layer k,hi,hj,hk,no⟩
        have bad : t ≤ mixedMaximum L := Nat.le_findGreatest ht layers
        omega

#print axioms grid_mixed_recurrence
end GridProfiles
