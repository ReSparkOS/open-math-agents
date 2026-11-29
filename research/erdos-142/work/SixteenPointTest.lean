import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Nine points pass all whole-interval packing counts on a sixteen-point interval

The true maximum for a three-term-progression-free set on this interval is
eight. Every list of positive steps is allowed, of any length, with repeats.
-/
namespace SixteenPointTest

def exampleSet : Finset ℕ := {1,2,4,6,7,9,13,14,15}

def oneStep (A : Finset ℕ) (h : ℕ) := A.filter (fun b => b+h ∈ A)

def bases (A : Finset ℕ) : List ℕ → Finset ℕ
  | [] => A
  | h::rest => bases (oneStep A h) rest

private theorem empty_bases (hs : List ℕ) : bases ∅ hs = ∅ := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simpa [bases,oneStep] using ih

private theorem large_step {A : Finset ℕ} (sub : A ⊆ exampleSet) {h : ℕ}
    (hh : 16 ≤ h) : oneStep A h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have inc : exampleSet ⊆ Finset.range 16 := by decide
  have small := Finset.mem_range.mp (inc (sub (Finset.mem_filter.mp hb).2))
  omega

private theorem count_one {a : ℕ} (ha : 0<a) : (oneStep exampleSet a).card ≤ 5 := by
  by_cases small : a < 16
  · have chk : ∀ i : Fin 16, (0 < i.val) → (oneStep exampleSet i.val).card ≤ 5 := by decide
    exact chk ⟨a,small⟩ ha
  · rw [large_step (A:=exampleSet) (by rfl) (by omega : 16≤a)]
    decide

private theorem count_two {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (oneStep (oneStep exampleSet a) b).card ≤ 1 := by
  by_cases sa : a < 16
  · by_cases sb : b < 16
    · have chk : ∀ i j : Fin 16, (0 < i.val) → (0 < j.val) →
          (oneStep (oneStep exampleSet i.val) j.val).card ≤ 1 := by decide
      exact chk ⟨a,sa⟩ ⟨b,sb⟩ ha hb
    · rw [large_step (A:=oneStep exampleSet a) (Finset.filter_subset _ _) (by omega : 16≤b)]
      decide
  · rw [large_step (A:=exampleSet) (by rfl) (by omega : 16≤a)]
    simp [oneStep]

private theorem no_step {A : Finset ℕ} (ha : A.card ≤ 1) {h : ℕ} (hh : 0<h) :
    oneStep A h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨left,right⟩ := Finset.mem_filter.mp hb
  have eqn := Finset.card_le_one.mp ha b left (b+h) right
  omega

theorem all_steps (hs : List ℕ) (pos : ∀ h ∈ hs, 0<h) :
    3^hs.length * (bases exampleSet hs).card ≤ 16 := by
  rcases hs with _|⟨a,rest⟩
  · decide
  have ha := pos a (by simp)
  rcases rest with _|⟨b,tail⟩
  · have bd := count_one ha
    change 3^1 * (oneStep exampleSet a).card ≤ 16
    omega
  have hb := pos b (by simp)
  have bd := count_two ha hb
  rcases tail with _|⟨c,more⟩
  · change 3^2 * (oneStep (oneStep exampleSet a) b).card ≤ 16
    omega
  have hc := pos c (by simp)
  simp [bases,no_step bd hc,empty_bases]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem eight_upper : rothNumberNat 8 ≤ 4 := by
  obtain ⟨C,hsub,hcard,hfree⟩ := rothNumberNat_spec 8
  by_contra! bad
  have test : ∀ s ∈ (Finset.range 8).powerset, 4<s.card →
      ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x+z=y+y ∧ x≠y := by decide
  obtain ⟨x,hx,y,hy,z,hz,eqn,ne⟩ := test C (Finset.mem_powerset.mpr hsub) (by omega)
  exact ne (hfree hx hy hz eqn)

theorem true_maximum : rothNumberNat 16 = 8 := by
  let W : Finset ℕ := {0,1,3,4,9,10,12,13}
  have sub : W ⊆ Finset.range 16 := by decide
  have free : ThreeAPFree (W : Set ℕ) := by
    intro x hx y hy z hz eqn
    exact (show ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, x+z=y+y → x=y by decide) x hx y hy z hz eqn
  have sz : W.card = 8 := by decide
  have low : 8 ≤ rothNumberNat 16 :=
    ThreeAPFree.le_rothNumberNat W free (fun x hx => Finset.mem_range.mp (sub hx)) sz
  have up := rothNumberNat_add_le 8 8
  change rothNumberNat 16 ≤ rothNumberNat 8 + rothNumberNat 8 at up
  have small := eight_upper
  omega

theorem example_size : exampleSet.card = 9 := by decide

#print axioms all_steps
#print axioms true_maximum
end SixteenPointTest
