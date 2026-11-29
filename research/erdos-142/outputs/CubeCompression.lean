import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# A subcube with many distinct sums relative to its number of generators

Steps have distinct labels but their values may repeat. Any nonempty family
contains a subcollection with at least R(d+1)/16 distinct subset sums, where
R is the original number of steps and d is the size of the selected basis.
-/

namespace CubeCompression
open scoped Pointwise

def sums (h : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => U.sum h)

private theorem mem_sums {h : ℕ → ℕ} {S : Finset ℕ} {x : ℕ} :
    x ∈ sums h S ↔ ∃ U ⊆ S, U.sum h = x := by simp [sums]

private theorem zero_mem (h : ℕ → ℕ) (S : Finset ℕ) : 0 ∈ sums h S :=
  mem_sums.mpr ⟨∅, Finset.empty_subset _, by simp⟩

private theorem sum_sub {h : ℕ → ℕ} {U V S : Finset ℕ} (hu : U ⊆ S)
    (hv : V ⊆ S) (hd : Disjoint U V) : sums h U + sums h V ⊆ sums h S := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨X,hX,rfl⟩ := mem_sums.mp hx
  obtain ⟨Y,hY,rfl⟩ := mem_sums.mp hy
  exact mem_sums.mpr ⟨X ∪ Y, Finset.union_subset (hX.trans hu) (hY.trans hv),
    Finset.sum_union (hd.mono hX hY)⟩

def independent (h : ℕ → ℕ) (D : Finset ℕ) : Prop := (sums h D).card = 2 ^ D.card
instance (h : ℕ → ℕ) (D : Finset ℕ) : Decidable (independent h D) :=
  inferInstanceAs (Decidable ((sums h D).card = 2 ^ D.card))

def candidates (h : ℕ → ℕ) (S : Finset ℕ) := S.powerset.filter (independent h)
def rank (h : ℕ → ℕ) (S : Finset ℕ) := (candidates h S).sup Finset.card

private theorem cand {h : ℕ → ℕ} {D S : Finset ℕ} :
    D ∈ candidates h S ↔ D ⊆ S ∧ independent h D := by simp [candidates]

private theorem basis (h : ℕ → ℕ) (S : Finset ℕ) :
    ∃ D ⊆ S, independent h D ∧ D.card = rank h S := by
  have he : ∅ ∈ candidates h S := cand.mpr ⟨Finset.empty_subset _, by simp [independent,sums]⟩
  obtain ⟨D,hD,hd⟩ := (candidates h S).exists_mem_eq_sup ⟨_,he⟩ Finset.card
  exact ⟨D,(cand.mp hD).1,(cand.mp hD).2,hd.symm⟩

private theorem rank_mono {h : ℕ → ℕ} {U V : Finset ℕ} (hu : U ⊆ V) :
    rank h U ≤ rank h V := by
  obtain ⟨D,hd,hi,eqn⟩ := basis h U
  rw [← eqn]
  exact Finset.le_sup (cand.mpr ⟨hd.trans hu,hi⟩)

private theorem rank_pos {h : ℕ → ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < h a) : 0 < rank h S := by
  obtain ⟨a,ha⟩ := hs
  have nonzero := (hp a ha).ne'
  have one : independent h {a} := by
    change (sums h (insert a ∅)).card = 2 ^ ({a}:Finset ℕ).card
    unfold sums
    rw [Finset.powerset_insert]
    simp [Ne.symm nonzero]
  have bound : ({a} : Finset ℕ).card ≤ rank h S :=
    Finset.le_sup (cand.mpr ⟨Finset.singleton_subset_iff.mpr ha,one⟩)
  simp only [Finset.card_singleton] at bound
  omega

private theorem span {h : ℕ → ℕ} {D S : Finset ℕ} (hd : D ⊆ S)
    (hi : independent h D) (hr : D.card = rank h S) (a : ℕ) (ha : a ∈ S) :
    ∃ x ∈ sums h D, ∃ y ∈ sums h D, h a + x = y := by
  classical
  by_cases had : a ∈ D
  · exact ⟨0,zero_mem h D,h a,mem_sums.mpr ⟨{a},Finset.singleton_subset_iff.mpr had,
      by simp⟩,by simp⟩
  by_contra! no
  let P := sums h D
  let Q := P.image (fun x => h a + x)
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro y hy hyQ
    obtain ⟨x,hx,eqn⟩ := Finset.mem_image.mp hyQ
    exact no x hx y hy eqn
  have union : P ∪ Q ⊆ sums h (insert a D) := by
    intro y hy
    obtain hP | hQ := Finset.mem_union.mp hy
    · obtain ⟨U,hU,eqn⟩ := mem_sums.mp hP
      exact mem_sums.mpr ⟨U,hU.trans (Finset.subset_insert _ _),eqn⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨U,hU,rfl⟩ := mem_sums.mp hx
      exact mem_sums.mpr ⟨insert a U, Finset.insert_subset_insert _ hU,
        Finset.sum_insert (fun e => had (hU e))⟩
  have qcard : Q.card = P.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ eqn => Nat.add_left_cancel eqn)
  have lower := Finset.card_le_card union
  rw [Finset.card_union_of_disjoint dis,qcard] at lower
  have upper : (sums h (insert a D)).card ≤ 2^(insert a D).card :=
    (Finset.card_image_le).trans_eq (Finset.card_powerset _)
  have hnew : independent h (insert a D) := by
    apply Nat.le_antisymm upper
    rw [Finset.card_insert_of_notMem had,pow_succ]
    change (sums h D).card = 2^D.card at hi
    change (sums h D).card + (sums h D).card ≤ _ at lower
    omega
  have bad : (insert a D).card ≤ rank h S :=
    Finset.le_sup (cand.mpr ⟨Finset.insert_subset ha hd,hnew⟩)
  rw [Finset.card_insert_of_notMem had,hr] at bad
  omega

private noncomputable def weight (d : ℕ) : ℝ := 2 * d / (2:ℝ)^d
private noncomputable def reserve (d : ℕ) : ℝ := 16 - (4*(d:ℝ)^2 + 12*d + 16)/(2:ℝ)^d

private theorem reserve_step (d : ℕ) :
    reserve (d+1) = reserve d + weight d * (d+1) := by
  simp only [reserve,weight,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

private theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

private theorem reserve_mono : Monotone reserve := monotone_nat_of_le_succ fun d => by
  rw [reserve_step]
  exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg d) (by positivity))

private theorem reserve_lt (d : ℕ) : reserve d < 16 := by unfold reserve; exact sub_lt_self _ (by positivity)

private theorem pays (d : ℕ) (hd : 0<d) :
    (d:ℝ) ≤ weight d * ((2:ℝ)^d-1) := by
  have two : (2:ℝ) ≤ 2^d := by
    calc (2:ℝ) = 2^(1:ℕ) := by norm_num
         _ ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  unfold weight
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).mpr
  nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) (sub_nonneg.mpr two)]

-- Remove a largest independent block. Its 2^d sums lower the remaining
-- volume by at least 2^d-1. The reserve pays for moving to a smaller rank.
private theorem peeling {h : ℕ → ℕ} {T : ℝ} (ht : 0 ≤ T) (S : Finset ℕ)
    (pos : ∀ a ∈ S, 0 < h a)
    (cap : ∀ U ⊆ S, U.Nonempty → ((sums h U).card : ℝ) ≤ T * (rank h U + 1)) :
    (S.card : ℝ) ≤ reserve (rank h S) * T + weight (rank h S) * (sums h S).card := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨D,hd,hi,hr⟩ := basis h S
    let U := S \ D
    have us : U ⊆ S := Finset.sdiff_subset
    have cardeq : U.card + D.card = S.card := Finset.card_sdiff_add_card_eq_card hd
    have ds := rank_pos hs pos
    have ul : U.card < S.card := by omega
    have smaller := peeling ht U (fun a ha => pos a (us ha))
      (fun V hv hne => cap V (hv.trans us) hne)
    let d := rank h S
    let e := rank h U
    have ed : e ≤ d := rank_mono us
    have weight_pos := weight_nonneg d
    have cost := pays d ds
    have hcard : (U.card:ℝ) + d = S.card := by exact_mod_cast (hr ▸ cardeq)
    have vol : ((sums h U).card : ℝ) + (2:ℝ)^d - 1 ≤ (sums h S).card := by
      have bound := cauchy_davenport_add_of_linearOrder_isCancelAdd
        (show (sums h U).Nonempty from ⟨0,zero_mem h U⟩)
        (show (sums h D).Nonempty from ⟨0,zero_mem h D⟩)
      have incl := Finset.card_le_card (sum_sub (h:=h) us hd Finset.sdiff_disjoint)
      have natbound : (sums h U).card + 2^d ≤ (sums h S).card + 1 := by
        change (sums h D).card = 2^D.card at hi
        rw [hi,hr] at bound
        dsimp [d]
        omega
      have realbound : ((sums h U).card:ℝ)+(2:ℝ)^d ≤ (sums h S).card+1 := by exact_mod_cast natbound
      linarith
    change (U.card : ℝ) ≤ reserve e*T + weight e*(sums h U).card at smaller
    change (S.card : ℝ) ≤ reserve d*T + weight d*(sums h S).card
    rcases eq_or_lt_of_le ed with eqn | lt
    · rw [eqn] at smaller
      linarith [mul_le_mul_of_nonneg_left vol weight_pos]
    · have rem : (U.card : ℝ) ≤ reserve d*T := by
        by_cases hu : U.Nonempty
        · have upper := cap U us hu
          change ((sums h U).card:ℝ) ≤ T*(e+1) at upper
          have step := reserve_step e
          have advance := mul_le_mul_of_nonneg_right (reserve_mono (show e+1 ≤ d by omega)) ht
          rw [step] at advance
          nlinarith only [smaller, mul_le_mul_of_nonneg_left upper (weight_nonneg e),advance]
        · have zero : U.card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hu]
          rw [zero,Nat.cast_zero]
          have rn : 0 ≤ reserve d := by
            have z := reserve_mono (Nat.zero_le d)
            simpa [reserve] using z
          exact mul_nonneg rn ht
      have one : 0 ≤ ((sums h U).card:ℝ) := by positivity
      have diff : (2:ℝ)^d - 1 ≤ (sums h S).card := by linarith
      linarith [mul_le_mul_of_nonneg_left diff weight_pos]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    simp only [Finset.card_empty,Nat.cast_zero]
    have rn : 0 ≤ reserve (rank h ∅) := by
      have step := reserve_mono (Nat.zero_le (rank h ∅))
      simpa [reserve] using step
    exact add_nonneg (mul_nonneg rn ht)
      (mul_nonneg (weight_nonneg _) (by positivity))
termination_by S.card

/-- From any nonempty family of positive steps, possibly repeated, select
some steps U and a nonempty basis D inside U. Every selected step is a
difference of basis subset sums, and 16 times the number of distinct subset
sums of U is at least the original number of steps times (basis size + 1). -/
theorem compress {h : ℕ → ℕ} {S : Finset ℕ} (hs : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < h a) :
    ∃ U ⊆ S, ∃ D ⊆ U, 0 < D.card ∧ independent h D ∧
      (∀ a ∈ U, ∃ x ∈ sums h D, ∃ y ∈ sums h D, h a + x = y) ∧
      S.card * (D.card + 1) ≤ 16 * (sums h U).card := by
  classical
  let T : ℝ := S.card / 16
  have tpos : 0 < T := by dsimp [T]; exact div_pos (by exact_mod_cast hs.card_pos) (by norm_num)
  by_contra! no
  have cap (U) (hu : U ⊆ S) (hne : U.Nonempty) :
      ((sums h U).card:ℝ) ≤ T*(rank h U+1) := by
    obtain ⟨D,hd,hi,hr⟩ := basis h U
    have dp := rank_pos hne (fun a ha => hp a (hu ha))
    have bad := no U hu D hd (by omega) hi (span hd hi hr)
    rw [hr] at bad
    have rr : (16:ℝ)*(sums h U).card < S.card*((rank h U:ℝ)+1) := by exact_mod_cast bad
    dsimp [T]; linarith
  have bound := peeling tpos.le S hp cap
  have upper := cap S (by rfl) hs
  have weighted := mul_le_mul_of_nonneg_left upper (weight_nonneg (rank h S))
  have strict := mul_lt_mul_of_pos_right (reserve_lt (rank h S+1)) tpos
  rw [reserve_step] at strict
  have tt : 16*T=S.card := by dsimp [T]; ring
  nlinarith only [bound,weighted,strict,tt]

#print axioms compress
end CubeCompression
