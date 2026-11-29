import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A finite, cardinality-preserving comparison between the integer interval
and a cyclic group. The modulus can be composite. -/
namespace PrimeIntervalTransfer

private theorem cast_injective_below {p a b : ℕ} (ha : a < p) (hb : b < p)
    (eqn : (a : ZMod p) = (b : ZMod p)) : a=b := by
  have h := (ZMod.natCast_eq_natCast_iff' a b p).mp eqn
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h

/-- Every progression-free subset of [0,N) transfers without loss, since
both endpoint sums in the midpoint equation are at most 2*(N-1). -/
theorem interval_image {p N : ℕ} [NeZero p] {A : Finset ℕ} (sub : A ⊆ Finset.range N)
    (noWrap : 2*(N-1) < p) (free : ThreeAPFree (A : Set ℕ)) :
    (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ThreeAPFree ((A.image (fun x : ℕ => (x : ZMod p)) : Finset (ZMod p)) : Set (ZMod p)) := by
  classical
  have ltN (x : ℕ) (hx : x ∈ A) : x < N := Finset.mem_range.mp (sub hx)
  constructor
  · apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact cast_injective_below (by have := ltN a ha; omega) (by have := ltN b hb; omega) hab
  · intro u hu v hv w hw mid
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
    have small₁ := ltN a ha
    have small₂ := ltN b hb
    have small₃ := ltN c hc
    have castRow : ((a+c : ℕ) : ZMod p) = ((b+b : ℕ) : ZMod p) := by
      simpa only [Nat.cast_add] using mid
    have row := cast_injective_below (by omega : a+c<p) (by omega : b+b<p) castRow
    exact congrArg (fun n : ℕ => (n : ZMod p)) (free ha hb hc row)

/-- The group upper bound immediately gives an ordinary integer upper bound. -/
theorem interval_le_modular {p N : ℕ} [NeZero p] (noWrap : 2*(N-1) < p) :
    rothNumberNat N ≤ addRothNumber (Finset.univ : Finset (ZMod p)) := by
  obtain ⟨A,sub,card,free⟩ := rothNumberNat_spec N
  have image := interval_image (p:=p) sub noWrap free
  rw [←card,←image.1]
  exact image.2.le_addRothNumber (Finset.subset_univ _)

/-- Taking least nonnegative representatives of a cyclic progression-free
set preserves its cardinality and integer progression-freeness. -/
theorem modular_le_interval (p : ℕ) [NeZero p] :
    addRothNumber (Finset.univ : Finset (ZMod p)) ≤ rothNumberNat p := by
  classical
  obtain ⟨A,_,card,free⟩ := addRothNumber_spec (Finset.univ : Finset (ZMod p))
  let B := A.image ZMod.val
  have bcard : B.card=A.card := Finset.card_image_of_injective A (ZMod.val_injective p)
  have inRange : ∀ i ∈ B, i < p := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact ZMod.val_lt a
  have bfree : ThreeAPFree (B : Set ℕ) := by
    intro a ha b hb c hc row
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
    have modRow := congrArg (fun n : ℕ => (n : ZMod p)) row
    simp only [Nat.cast_add,ZMod.natCast_zmod_val] at modRow
    exact congrArg ZMod.val (free hu hv hw modRow)
  exact ThreeAPFree.le_rothNumberNat B bfree inRange (bcard.trans card)

/-- When the cyclic modulus is at most twice the interval length, lifting
the group set and splitting its interval loses at most a factor of two. -/
theorem modular_le_twice_interval {p N : ℕ} [NeZero p] (hp : p ≤ 2*N) :
    addRothNumber (Finset.univ : Finset (ZMod p)) ≤ 2*rothNumberNat N := by
  refine (modular_le_interval p).trans ?_
  have h : p ≤ N+N := by omega
  have s := (rothNumberNat.monotone h).trans (rothNumberNat_add_le N N)
  omega

#print axioms interval_image
#print axioms interval_le_modular
#print axioms modular_le_interval
#print axioms modular_le_twice_interval
end PrimeIntervalTransfer
