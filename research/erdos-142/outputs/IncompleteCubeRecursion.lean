import BinaryBlockNeighbors
import RobustSaturatedOverlaps

/-! Cardinal form of the locked-partner argument for disjoint finite binary blocks. -/
namespace IncompleteCubeRecursion
open BinaryBlockNeighbors RobustSaturatedOverlaps SaturatedDigitSubstitution
open private mate mate_mem mate_of_step mate_step step_rev from RobustSaturatedOverlaps

def part (Q : Finset ℤ) (t : ℤ) := Q.image (fun u => t+u)

@[simp] theorem mem_part {Q : Finset ℤ} {t x : ℤ} :
    x∈part Q t ↔ ∃ u∈Q, x=t+u := by
  simp only [part, Finset.mem_image]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem card_part (Q : Finset ℤ) (t : ℤ) : (part Q t).card=Q.card :=
  Finset.card_image_of_injective _ (fun _ _ h => by omega)

def whole (T Q : Finset ℤ) := T.biUnion (part Q)

private theorem part_le {T Q : Finset ℤ} {t : ℤ} (ht : t∈T) : part Q t⊆whole T Q :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨t,ht,hx⟩

private theorem parted {T Q : Finset ℤ} (sep : separated (T:Set ℤ) (Q:Set ℤ))
    {t t' : ℤ} (ht : t∈T) (ht' : t'∈T) (ne : t≠t') : Disjoint (part Q t) (part Q t') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u,hu,e⟩ := mem_part.mp hx
  obtain ⟨v,hv,e'⟩ := mem_part.mp hx'
  exact ne (sep ht ht' hu hv (by omega))

/-- The unpaired sites in an occupied block connected to a displaced full
partner constitute at least half the block. The step k may have either sign. -/
theorem half_locked {A Q : Finset ℤ} {t t' k : ℤ} (free : ThreeAPFree (A:Set ℤ))
    (qfree : ThreeAPFree (Q:Set ℤ)) (hull : fills (Q:Set ℤ))
    (left : part Q t ⊆ A) (right : part Q t' ⊆ A)
    (dis : Disjoint (part Q t) (part Q t')) (offset : t+k≠t')
    (link : ∃ x∈Q, ∃ y∈Q, t+x+k=t'+y) :
    Q.card ≤ 2*((part Q t)∩missing A k).card := by
  have blk (s x : ℤ) : x∈block s (Q:Set ℤ) ↔ x∈part Q s := mem_part.symm
  have locks := locked free hull (fun x hx => left ((blk t x).mp hx))
    (fun x hx => right ((blk t' x).mp hx))
    (Set.disjoint_left.mpr (fun _ hx hx' => Finset.disjoint_left.mp dis
      ((blk t _).mp hx) ((blk t' _).mp hx'))) link
  let U := Q.filter (fun u => u+(t+k-t')∈Q)
  have hu : 2*U.card≤Q.card := displaced_half qfree (by omega : t+k-t'≠0)
  have sub : Q\U ⊆ (((part Q t)∩missing A k).image (fun y => y-t)) := by
    intro u h
    obtain ⟨uq,nu⟩ := Finset.mem_sdiff.mp h
    have no : u+(t+k-t')∉Q := fun hm => nu (Finset.mem_filter.mpr ⟨uq,hm⟩)
    have atq : t+u∈part Q t := mem_part.mpr ⟨u,uq,rfl⟩
    have lock := locks u uq
    have neg : t+u+k∉A := by
      intro e
      obtain ⟨v,hv,eq⟩ := lock.1 e
      change t+u+k=t'+v at eq
      have same : u+(t+k-t')=v := by omega
      exact no (same ▸ hv)
    exact Finset.mem_image.mpr ⟨t+u,Finset.mem_inter.mpr ⟨atq,
      mem_missing.mpr ⟨left atq,neg,lock.2⟩⟩,by omega⟩
  have c1 := Finset.card_le_card sub
  have c2 := Finset.card_image_le (s:=(part Q t)∩missing A k) (f:=fun y : ℤ => y-t)
  have c3 := Finset.card_sdiff_of_subset (show U⊆Q from Finset.filter_subset _ _)
  omega

theorem missing_neg (A : Finset ℤ) (k : ℤ) : missing A (-k)=missing A k := by
  ext x
  simp only [mem_missing,sub_neg_eq_add,←sub_eq_add_neg]
  tauto

private theorem local_bound {A T Q : Finset ℤ} {t k : ℤ} (kp : 0<k)
    (free : ThreeAPFree (A:Set ℤ)) (qfree : ThreeAPFree (Q:Set ℤ))
    (hull : fills (Q:Set ℤ)) (sep : separated (T:Set ℤ) (Q:Set ℤ))
    (inside : whole T Q ⊆ A) (apart : ∀ u∈Q, ∀ v∈Q, u+k≠v)
    (defect : t∈missing T k) :
    Q.card ≤ 2*((part Q t)∩missing A k).card +
      ((part Q t)∩((A\whole T Q).image (mate A k))).card := by
  obtain ⟨ht,tpos,tneg⟩ := mem_missing.mp defect
  let link (k' : ℤ) := ∃ t'∈T, ∃ x∈Q, ∃ y∈Q, t+x+k'=t'+y
  have local_half (k' : ℤ) (nk : k'=k ∨ k'= -k) (joined : link k') :
      Q.card ≤ 2*((part Q t)∩missing A k).card := by
    obtain ⟨s,hs,x,hx,y,hy,eq⟩ := joined
    have ts : t≠s := by
      rintro rfl
      rcases nk with rfl|rfl
      · exact apart x hx y hy (by omega)
      · exact apart y hy x hx (by omega)
    have off : t+k'≠s := by
      intro e
      rcases nk with rfl|rfl
      · exact tpos (e ▸ hs)
      · exact tneg (by convert hs using 1; omega)
    have v := half_locked free qfree hull (fun _ h => inside (part_le ht h))
      (fun _ h => inside (part_le hs h)) (parted sep ht hs ts) off ⟨x,hx,y,hy,eq⟩
    rcases nk with rfl|rfl
    · exact v
    · simpa only [missing_neg] using v
  by_cases p : link k
  · exact Nat.le_trans (local_half k (Or.inl rfl) p) (Nat.le_add_right _ _)
  by_cases n : link (-k)
  · exact Nat.le_trans (local_half (-k) (Or.inr rfl) n) (Nat.le_add_right _ _)
  let W := (A\whole T Q).image (mate A k)
  have cov : part Q t⊆(part Q t∩missing A k) ∪ (part Q t∩W) := by
    intro x hx
    by_cases hm : x∈missing A k
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hm⟩)
    have xa := inside (part_le ht hx)
    let z := mate A k x
    have za : z∈A := mate_mem xa hm
    have st := mate_step A k x
    have zb : z∉whole T Q := by
      intro zg
      obtain ⟨s,hs,zs⟩ := Finset.mem_biUnion.mp zg
      obtain ⟨u,hu,eu⟩ := mem_part.mp hx
      obtain ⟨v,hv,ev⟩ := mem_part.mp zs
      change z=x+k ∨ z=x-k at st
      rcases st with a|a
      · exact p ⟨s,hs,u,hu,v,hv,by omega⟩
      · exact n ⟨s,hs,u,hu,v,hv,by omega⟩
    have mx : mate A k z=x := mate_of_step free kp za xa (step_rev st)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,
      Finset.mem_image.mpr ⟨z,Finset.mem_sdiff.mpr ⟨za,zb⟩,mx⟩⟩)
  have c1 := Finset.card_le_card cov
  have c2 := Finset.card_union_le (part Q t∩missing A k) (part Q t∩W)
  rw [card_part] at c1
  change Q.card ≤ 2*(part Q t∩missing A k).card+(part Q t∩W).card
  omega

private theorem sum_inter_bound {T Q S D : Finset ℤ}
    (sep : separated (T:Set ℤ) (Q:Set ℤ)) (sub : S⊆T) :
    ∑ t ∈ S, (part Q t∩D).card ≤ D.card := by
  let C (t : ℤ) := part Q t∩D
  have union_sub : S.biUnion C⊆D := by
    intro x h
    obtain ⟨_,_,j⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_inter.mp j).2
  have h := Finset.card_le_card union_sub
  rw [Finset.card_biUnion] at h
  · exact h
  · intro t ht s hs ne
    exact (parted sep (sub ht) (sub hs) ne).mono
      (Finset.inter_subset_left) (Finset.inter_subset_left)

/-- The missing centers in direction k account for at most twice the total
missing sites in A plus the sites outside the union of the original blocks. -/
theorem incomplete_blocks {A T Q : Finset ℤ} {k : ℤ} (kp : 0<k)
    (free : ThreeAPFree (A:Set ℤ)) (qfree : ThreeAPFree (Q:Set ℤ))
    (hull : fills (Q:Set ℤ)) (sep : separated (T:Set ℤ) (Q:Set ℤ))
    (inside : whole T Q ⊆ A) (apart : ∀ u∈Q, ∀ v∈Q, u+k≠v) :
    (missing T k).card*Q.card ≤ 2*(missing A k).card + (A\whole T Q).card := by
  let S := missing T k
  let E := missing A k
  let W := (A\whole T Q).image (mate A k)
  have ssub : S⊆T := fun _ h => (mem_missing.mp h).1
  have loc (t : ℤ) (ht : t∈S) :
      Q.card≤2*(part Q t∩E).card+(part Q t∩W).card :=
    local_bound kp free qfree hull sep inside apart ht
  have h := Finset.sum_le_sum loc
  change (∑ _t ∈ S, Q.card) ≤ ∑ t ∈ S, (2*(part Q t∩E).card+(part Q t∩W).card) at h
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at h
  have he := sum_inter_bound (D:=E) sep ssub
  have hw := sum_inter_bound (D:=W) sep ssub
  have hcard : W.card ≤ (A\whole T Q).card := Finset.card_image_le
  change S.card*Q.card ≤ 2*E.card+(A\whole T Q).card
  omega

theorem card_whole {T Q : Finset ℤ} (sep : separated (T:Set ℤ) (Q:Set ℤ)) :
    (whole T Q).card=T.card*Q.card := by
  unfold whole
  rw [Finset.card_biUnion]
  · simp [card_part]
  · exact fun i hi j hj ne => parted sep hi hj ne

/-- Site form: all points not accounted for by a fully aligned pair cost at
most twice the missing sites at k plus twice the uncovered sites of A. -/
theorem recursion {A T Q : Finset ℤ} {k : ℤ} (kp : 0<k)
    (free : ThreeAPFree (A:Set ℤ)) (tfree : ThreeAPFree (T:Set ℤ))
    (qfree : ThreeAPFree (Q:Set ℤ)) (hull : fills (Q:Set ℤ))
    (sep : separated (T:Set ℤ) (Q:Set ℤ)) (inside : whole T Q ⊆ A)
    (apart : ∀ u∈Q, ∀ v∈Q, u+k≠v) :
    A.card ≤ 2*(lower T k).card*Q.card+2*(missing A k).card+2*(A\whole T Q).card := by
  have h := incomplete_blocks kp free qfree hull sep inside apart
  have sz := Finset.card_sdiff_of_subset inside
  have sc := Finset.card_le_card inside
  rw [card_whole sep] at sz sc
  have eq := congrArg (·*Q.card) (count_missing tfree kp)
  simp only [Nat.add_mul] at eq
  omega

/-- All full translates of a nonnegative, hull-filling finite alphabet with
minimum zero in a progression-free set are separated automatically. -/
theorem separated_of_fills {A T Q : Finset ℤ} (free : ThreeAPFree (A:Set ℤ))
    (hull : fills (Q:Set ℤ)) (inside : whole T Q ⊆ A) (zero : 0∈Q)
    (pos : ∀ u∈Q, 0≤u) : separated (T:Set ℤ) (Q:Set ℤ) := by
  have le {t s u v : ℤ} (ht : t∈T) (hs : s∈T) (hu : u∈Q) (hv : v∈Q)
      (eq : t+u=s+v) : s≤t := by
    obtain ⟨a,ha,b,hb,rep⟩ := hull zero hv hu
    have h (r z : ℤ) (hr : r∈T) (hz : z∈Q) : r+z∈A :=
      inside (part_le hr (mem_part.mpr ⟨z,hz,rfl⟩))
    have tt : t∈A := by simpa using h t 0 ht zero
    have ap := free (h s b hs hb) (h s a hs ha) tt
      (show (s+b)+t=(s+a)+(s+a) by omega)
    have nonneg := pos a ha
    omega
  intro t ht s hs u hu v hv eq
  exact le_antisymm (le hs ht hv hu eq.symm) (le ht hs hu hv eq)

#print axioms half_locked
#print axioms incomplete_blocks
#print axioms recursion
#print axioms separated_of_fills
end IncompleteCubeRecursion
