import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# What pair-distance counts can detect about three-term progressions

Both sets in the main construction lie in the same interval of length 27L.
For every signed distance and every starting residue modulo 2L they give the
same pair count. One set is progression-free; the other contains disjoint
three-term progressions. The parameter L is any positive integer.

All intervals in this file begin at zero. Translation by one recovers the
convention [1,N] for the extremal problem.
-/
namespace MidpointProfiles

def leftSeed : Finset ℕ := {0,1,4,5,11,13}
def rightSeed : Finset ℕ := {0,3,7,11,12,13}

private theorem seed_free : ThreeAPFree (leftSeed : Set ℕ) := by
  intro x hx y hy z hz he
  exact (show ∀ x ∈ leftSeed, ∀ y ∈ leftSeed, ∀ z ∈ leftSeed, x+z=y+y → x=y by decide)
    x hx y hy z hz he

private theorem seed_equal (f : ℤ → ℕ) :
    (∑ x ∈ leftSeed, ∑ y ∈ leftSeed, f ((y:ℤ)-x)) =
    (∑ x ∈ rightSeed, ∑ y ∈ rightSeed, f ((y:ℤ)-x)) := by
  norm_num [leftSeed, rightSeed, Finset.sum_insert, Finset.sum_singleton]
  ac_rfl

def pack (m : ℕ) (U C : Finset ℕ) :=
  (U ×ˢ C).image (fun p => m*p.1+p.2)

private theorem pack_inj {m : ℕ} {U C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m) :
    Set.InjOn (fun p : ℕ × ℕ => m*p.1+p.2) (U ×ˢ C : Finset _) := by
  rintro ⟨u,c⟩ hp ⟨v,e⟩ hq h
  have hc := hC c (Finset.mem_product.mp hp).2
  have he := hC e (Finset.mem_product.mp hq).2
  change m*u+c = m*v+e at h
  have heq : c=e := by
    have H : (m*u+c)%m = (m*v+e)%m := congrArg (fun n => n%m) h
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt he] using H
  subst e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)) rfl

private theorem pack_card {m : ℕ} {U C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m) :
    (pack m U C).card = U.card*C.card := by
  rw [pack, Finset.card_image_of_injOn (pack_inj hm hC), Finset.card_product]

/-- Starting points of the four-point pattern x, x+m, x+4m, x+5m. -/
def fourStarts (m : ℕ) (A : Finset ℕ) :=
  A.filter (fun x => ∀ d ∈ ({1,4,5} : Finset ℕ), x+d*m ∈ A)

private theorem high_digit {m : ℕ} {U C : Finset ℕ} (hm : 0<m)
    (hC : ∀ c∈C, c<m) {c : ℕ} (hc : c∈C) (j : ℕ) :
    m*j+c ∈ pack m U C ↔ j∈U := by
  constructor
  · intro h
    obtain ⟨⟨v,e⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hvU,heC⟩ := Finset.mem_product.mp hp
    have p1 : (v,e) ∈ (insert j U) ×ˢ C :=
      Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hvU,heC⟩
    have p2 : (j,c) ∈ (insert j U) ×ˢ C :=
      Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,hc⟩
    have hpq : (v,e)=(j,c) := pack_inj hm hC p1 p2 he
    have hj : v=j := congrArg Prod.fst hpq
    exact hj ▸ hvU
  · intro hj
    exact Finset.mem_image.mpr ⟨(j,c),Finset.mem_product.mpr ⟨hj,hc⟩,rfl⟩

private theorem four_scale {m : ℕ} {U C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m) :
    fourStarts m (pack m U C) = pack m (fourStarts 1 U) C := by
  have shift (j c d : ℕ) (hc : c ∈ C) :
      m*j+c+d*m ∈ pack m U C ↔ j+d ∈ U := by
    rw [show m*j+c+d*m=m*(j+d)+c by ring]
    exact high_digit hm hC hc (j+d)
  ext x
  constructor
  · intro hx
    obtain ⟨hbase,hsteps⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨j,c⟩,hp,rfl⟩ := Finset.mem_image.mp hbase
    obtain ⟨hj,hc⟩ := Finset.mem_product.mp hp
    apply Finset.mem_image.mpr
    refine ⟨(j,c),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hj,?_⟩,hc⟩,rfl⟩
    intro d hd
    simpa only [Nat.mul_one] using (shift j c d hc).mp (hsteps d hd)
  · intro hx
    obtain ⟨⟨j,c⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hj,hc⟩ := Finset.mem_product.mp hp
    obtain ⟨hbase,hsteps⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨(high_digit hm hC hc j).mpr hbase,?_⟩
    intro d hd
    exact (shift j c d hc).mpr (by simpa only [Nat.mul_one] using hsteps d hd)

theorem distinguishing_boxes {m : ℕ} {C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m) :
    (fourStarts m (pack m leftSeed C)).card = C.card ∧
    (fourStarts m (pack m rightSeed C)).card = 0 := by
  rw [four_scale hm hC, four_scale hm hC, pack_card hm hC, pack_card hm hC]
  rw [show (fourStarts 1 leftSeed).card=1 by decide,
    show (fourStarts 1 rightSeed).card=0 by decide]
  simp

/-- A weighted version of all signed distance counts, keeping the origin's residue. -/
def tally (m : ℕ) (A : Finset ℕ) (f : ℕ → ℤ → ℕ) :=
  ∑ x ∈ A, ∑ y ∈ A, f (x%m) ((y:ℤ)-x)

private theorem sum_pack {m : ℕ} {U C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m)
    (g : ℕ → ℕ) :
    ∑ x ∈ pack m U C, g x = ∑ u ∈ U, ∑ c ∈ C, g (m*u+c) := by
  rw [pack,Finset.sum_image (pack_inj hm hC),Finset.sum_product]

private theorem tally_expand {m : ℕ} {U C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m)
    (f : ℕ → ℤ → ℕ) :
    tally m (pack m U C) f =
      ∑ c ∈ C, ∑ e ∈ C, ∑ u ∈ U, ∑ v ∈ U,
        f c ((m:ℤ)*((v:ℤ)-u)+(e:ℤ)-c) := by
  classical
  simp only [tally, sum_pack hm hC]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro v hv
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hC c hc)]
  congr 1
  push_cast
  ring

theorem same_tallies {m : ℕ} {C : Finset ℕ} (hm : 0<m) (hC : ∀ c∈C, c<m)
    (f : ℕ → ℤ → ℕ) :
    tally m (pack m leftSeed C) f = tally m (pack m rightSeed C) f := by
  simp only [tally_expand hm hC]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro e he
  exact seed_equal (fun d => f c ((m:ℤ)*d+(e:ℤ)-c))

private theorem pack_free {L : ℕ} {U C : Finset ℕ} (hL : 0<L)
    (hC : C ⊆ Finset.range L) (hu : ThreeAPFree (U : Set ℕ)) (hc : ThreeAPFree (C : Set ℕ)) :
    ThreeAPFree (pack (2*L) U C : Set ℕ) := by
  intro x hx y hy z hz eqn
  obtain ⟨⟨u,a⟩, hua, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨v,b⟩, hvb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨w,c⟩, hwc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hU,ha⟩ := Finset.mem_product.mp hua
  obtain ⟨hV,hb⟩ := Finset.mem_product.mp hvb
  obtain ⟨hW,hd⟩ := Finset.mem_product.mp hwc
  have ba := Finset.mem_range.mp (hC ha)
  have bb := Finset.mem_range.mp (hC hb)
  have bc := Finset.mem_range.mp (hC hd)
  let m := 2*L
  change (m*u+a)+(m*w+c) = (m*v+b)+(m*v+b) at eqn
  have e : m*(u+w)+(a+c) = m*(v+v)+(b+b) := by linarith only [eqn]
  have hac : a+c < m := by dsimp [m]; omega
  have hbb : b+b < m := by dsimp [m]; omega
  have low : a+c=b+b := by
    have H : (m*(u+w)+(a+c))%m = (m*(v+v)+(b+b))%m := congrArg (fun n => n%m) e
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hac,Nat.mod_eq_of_lt hbb] using H
  have high : u+w=v+v := Nat.eq_of_mul_eq_mul_left (by dsimp [m]; omega : 0<m)
    (Nat.add_right_cancel (low ▸ e : m*(u+w)+(b+b) = m*(v+v)+(b+b)))
  have ab : a=b := hc ha hb hd low
  have uv : u=v := hu hU hV hW high
  change m*u+a=m*v+b
  rw [ab,uv]

private theorem in_interval {L : ℕ} {U C : Finset ℕ} (hC : C ⊆ Finset.range L)
    (hu : ∀ u ∈ U, u ≤ 13) :
    pack (2*L) U C ⊆ Finset.range (27*L) := by
  intro x hx
  obtain ⟨⟨u,c⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu',hc⟩ := Finset.mem_product.mp h
  have small := Finset.mem_range.mp (hC hc)
  have big := Nat.mul_le_mul_left (2*L) (hu u hu')
  apply Finset.mem_range.mpr
  change 2*L*u+c < 27*L
  omega

private theorem subadd_blocks (L : ℕ) : ∀ k : ℕ, rothNumberNat (k*L) ≤ k*rothNumberNat L
  | 0 => by simp
  | k+1 => by
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right (subadd_blocks L k) _)

private theorem right_contains {m : ℕ} {C : Finset ℕ} {c : ℕ} (hc : c∈C)
    {j : ℕ} (hj : j ∈ rightSeed) : m*j+c ∈ pack m rightSeed C :=
  Finset.mem_image.mpr ⟨(j,c),Finset.mem_product.mpr ⟨hj,hc⟩,rfl⟩

private theorem right_capacity {L : ℕ} (hL : 0<L) {C : Finset ℕ}
    (hC : C ⊆ Finset.range L) (freeC : ThreeAPFree (C : Set ℕ)) :
    addRothNumber (pack (2*L) rightSeed C) = 5*C.card := by
  let m := 2*L
  have hm : 0<m := by dsimp [m]; omega
  have low (c) (hc : c ∈ C) : c<m := by
    have := Finset.mem_range.mp (hC hc)
    dsimp [m]; omega
  apply Nat.le_antisymm
  · obtain ⟨D,hD,hsize,hfree⟩ := addRothNumber_spec (pack m rightSeed C)
    let J := fun c => rightSeed.filter (fun j => m*j+c ∈ D)
    have jcard (c : ℕ) : (J c).card ≤ 5 := by
      have proper : J c ⊂ rightSeed := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro full
        have inc {j : ℕ} (hj : j ∈ rightSeed) : m*j+c ∈ D :=
          (Finset.mem_filter.mp (full.symm ▸ hj : j ∈ J c)).2
        have bad := hfree (inc (j:=3) (by decide)) (inc (j:=7) (by decide))
          (inc (j:=11) (by decide)) (by ring)
        omega
      have := Finset.card_lt_card proper
      have size : rightSeed.card = 6 := by decide
      omega
    let K := fun c => (J c).image (fun j => m*j+c)
    have cover : D ⊆ C.biUnion K := by
      intro v hv
      obtain ⟨⟨j,c⟩,hp,he⟩ := Finset.mem_image.mp (hD hv)
      obtain ⟨hj,hc⟩ := Finset.mem_product.mp hp
      exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr
        ⟨j,Finset.mem_filter.mpr ⟨hj, he ▸ hv⟩,he⟩⟩
    rw [← hsize]
    calc
      _ ≤ (C.biUnion K).card := Finset.card_le_card cover
      _ ≤ ∑ c ∈ C, (K c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, 5 := Finset.sum_le_sum (fun c _ => Finset.card_image_le.trans (jcard c))
      _ = _ := by simp [Nat.mul_comm]
  · let V := rightSeed.erase 11
    have freeV : ThreeAPFree (V : Set ℕ) := by
      intro x hx y hy z hz he
      exact (show ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x+z=y+y → x=y by decide)
        x hx y hy z hz he
    have sub : pack m V C ⊆ pack m rightSeed C := by
      intro v hv
      obtain ⟨⟨j,c⟩,hp,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hj,hc⟩ := Finset.mem_product.mp hp
      exact right_contains hc (Finset.erase_subset _ _ hj)
    have bound := (pack_free hL hC freeV freeC).le_addRothNumber sub
    have hs : V.card=5 := by decide
    change (pack m V C).card ≤ addRothNumber (pack m rightSeed C) at bound
    rw [pack_card hm low, hs] at bound
    exact bound

/-- At every positive scale L the two sets agree on all origin-resolved
pair counts modulo 2L. A attains at least 2/9 of the unrestricted optimum
in this interval; B has a largest progression-free subset of exactly 5/6
of its own size. -/
theorem interval_twins (L : ℕ) (hL : 0<L) :
    ∃ A B : Finset ℕ, A ⊆ Finset.range (27*L) ∧ B ⊆ Finset.range (27*L) ∧
      A.card = 6*rothNumberNat L ∧ A.card = B.card ∧
      2*rothNumberNat (27*L) ≤ 9*A.card ∧ ThreeAPFree (A : Set ℕ) ∧
      6*addRothNumber B = 5*B.card ∧
      (∀ f : ℕ → ℤ → ℕ, tally (2*L) A f = tally (2*L) B f) ∧
      (fourStarts (2*L) A).card = rothNumberNat L ∧
      (fourStarts (2*L) B).card = 0 := by
  obtain ⟨C,hC,hsize,hfree⟩ := rothNumberNat_spec L
  have low (c) (hc : c∈C) : c<2*L := by
    have := Finset.mem_range.mp (hC hc)
    omega
  have A := pack_card (U:=leftSeed) (by omega : 0<2*L) low
  have B := pack_card (U:=rightSeed) (by omega : 0<2*L) low
  rw [show leftSeed.card=6 by decide] at A
  rw [show rightSeed.card=6 by decide] at B
  refine ⟨_,_,in_interval hC (U:=leftSeed) (by decide),
    in_interval hC (U:=rightSeed) (by decide), A.trans (by rw [hsize]), A.trans B.symm, ?_,
    pack_free hL hC seed_free hfree, ?_, same_tallies (by omega) low, ?_⟩
  · have := subadd_blocks L 27
    omega
  · rw [right_capacity hL hC hfree,B]
    omega
  · rw [← hsize]
    exact distinguishing_boxes (by omega) low

#print axioms interval_twins

end MidpointProfiles
