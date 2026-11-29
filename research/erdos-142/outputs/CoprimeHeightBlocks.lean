import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! A finite route to lower bounds on the actual integer interval. Coprime
cyclic blocks multiply in size while their height ranges add. -/
namespace CoprimeHeightBlocks

structure Block (m : ℕ) where
  points : Finset (ZMod m)
  height : ZMod m → ℕ
  cap : ℕ
  bounded : ∀ x∈points, height x ≤ cap
  gap : ∀ x∈points, ∀ y∈points, ∀ z∈points, x+z=y+y →
    2*height y ≤ height x+height z ∧ (x≠z → 2*height y < height x+height z)

/-- A rescaled real height whose strict gaps reach two can be rounded down. -/
noncomputable def ofRealHeight {m : ℕ} (S : Finset (ZMod m)) (f : ZMod m → ℝ)
    (U : ℝ) (bounds : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ U)
    (gaps : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z=y+y →
      2*f y ≤ f x+f z ∧ (x ≠ z → 2*f y+2 ≤ f x+f z)) : Block m where
  points := S
  height x := ⌊f x⌋₊
  cap := ⌊U⌋₊
  bounded x hx := Nat.floor_mono (bounds x hx).2
  gap x hx y hy z hz eqn := by
    obtain ⟨w,s⟩ := gaps x hx y hy z hz eqn
    by_cases same : x = z
    · subst z
      have le : ⌊f y⌋₊ ≤ ⌊f x⌋₊ := Nat.floor_mono (by linarith)
      exact ⟨by omega, by simp⟩
    · have half := Nat.floor_le (bounds y hy).1
      have lx := Nat.lt_floor_add_one (f x)
      have lz := Nat.lt_floor_add_one (f z)
      have strict : 2 * (⌊f y⌋₊ : ℝ) < (⌊f x⌋₊ : ℝ) + (⌊f z⌋₊ : ℝ) := by
        linarith [s same]
      have strictNat : 2 * ⌊f y⌋₊ < ⌊f x⌋₊ + ⌊f z⌋₊ := by exact_mod_cast strict
      exact ⟨strictNat.le, fun _ => strictNat⟩

private theorem in_crt {m n : ℕ} (c : m.Coprime n) (A : Block m) (B : Block n)
    (x : ZMod (m*n)) :
    x ∈ (A.points ×ˢ B.points).map (ZMod.chineseRemainder c).symm.toEquiv.toEmbedding ↔
    ((ZMod.chineseRemainder c) x).1 ∈ A.points ∧ ((ZMod.chineseRemainder c) x).2 ∈ B.points := by
  constructor
  · rintro hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
    simpa using Finset.mem_product.mp hp
  · intro h
    exact Finset.mem_map.mpr ⟨(ZMod.chineseRemainder c) x,Finset.mem_product.mpr h,by simp⟩

noncomputable def combine {m n : ℕ} (c : m.Coprime n) (A : Block m) (B : Block n) :
    Block (m*n) where
  points := (A.points ×ˢ B.points).map (ZMod.chineseRemainder c).symm.toEquiv.toEmbedding
  height x := A.height ((ZMod.chineseRemainder c) x).1+B.height ((ZMod.chineseRemainder c) x).2
  cap := A.cap+B.cap
  bounded x hx := by
    obtain ⟨h,k⟩ := (in_crt c A B x).mp hx
    exact Nat.add_le_add (A.bounded _ h) (B.bounded _ k)
  gap x hx y hy z hz he := by
    let e := ZMod.chineseRemainder c
    obtain ⟨xa,xb⟩ := (in_crt c A B x).mp hx
    obtain ⟨ya,yb⟩ := (in_crt c A B y).mp hy
    obtain ⟨za,zb⟩ := (in_crt c A B z).mp hz
    have cp : e x+e z=e y+e y := by simpa using congrArg e he
    have a := A.gap _ xa _ ya _ za (congrArg Prod.fst cp)
    have b := B.gap _ xb _ yb _ zb (congrArg Prod.snd cp)
    constructor
    · omega
    · intro h
      have ne : (e x).1 ≠ (e z).1 ∨ (e x).2 ≠ (e z).2 := by
        by_contra! eqn
        exact h (e.injective (Prod.ext eqn.1 eqn.2))
      rcases ne with na|nb
      · have := a.2 na
        omega
      · have := b.2 nb
        omega

theorem combine_card {m n : ℕ} (c : m.Coprime n) (A : Block m) (B : Block n) :
    (combine c A B).points.card = A.points.card * B.points.card := by
  simp [combine]

theorem interval_bound {m : ℕ} [NeZero m] (A : Block m) :
    A.points.card ≤ (A.cap+1)*rothNumberNat m := by
  classical
  let P := A.points.image ZMod.val
  let level (x : ℕ) := A.height (x : ZMod m)
  have mem {i : ℕ} (hi : i∈P) : i<m ∧ (i : ZMod m)∈A.points := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨ZMod.val_lt x,by simpa using hx⟩
  have bound (t : ℕ) : (P.filter (fun x => level x=t)).card ≤ rothNumberNat m := by
    let D := P.filter (fun x => level x=t)
    have included : D ⊆ Finset.range m := fun i hi =>
      Finset.mem_range.mpr (mem (Finset.mem_filter.mp hi).1).1
    have free : ThreeAPFree (D : Set ℕ) := by
      intro x hx y hy z hz h
      obtain ⟨xp,xt⟩ := Finset.mem_filter.mp hx
      obtain ⟨yp,yt⟩ := Finset.mem_filter.mp hy
      obtain ⟨zp,zt⟩ := Finset.mem_filter.mp hz
      have mod_eq : (x : ZMod m)+(z : ZMod m)=(y : ZMod m)+(y : ZMod m) := by
        simpa only [Nat.cast_add] using congrArg (fun u : ℕ => (u : ZMod m)) h
      have gap := A.gap _ (mem xp).2 _ (mem yp).2 _ (mem zp).2 mod_eq
      change A.height (x : ZMod m) = t at xt
      change A.height (y : ZMod m) = t at yt
      change A.height (z : ZMod m) = t at zt
      have same : (x : ZMod m)=(z : ZMod m) := by
        by_contra ne
        have lt := gap.2 ne
        omega
      have lift := congrArg ZMod.val same
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem xp).1, Nat.mod_eq_of_lt (mem zp).1] at lift
      omega
    exact free.le_addRothNumber included
  calc
    A.points.card = P.card := (Finset.card_image_of_injective _ (ZMod.val_injective m)).symm
    _ = ∑ t ∈ Finset.range (A.cap+1), (P.filter (fun x => level x=t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (A.bounded _ (mem hx).2)))
    _ ≤ ∑ _t ∈ Finset.range (A.cap+1), rothNumberNat m := Finset.sum_le_sum (fun t _ => bound t)
    _ = _ := by simp

theorem coprime_interval_bound {m n : ℕ} [NeZero (m*n)] (c : m.Coprime n)
    (A : Block m) (B : Block n) :
    A.points.card*B.points.card ≤ (A.cap+B.cap+1)*rothNumberNat (m*n) := by
  rw [← combine_card c A B]
  exact interval_bound (combine c A B)

#print axioms combine_card
#print axioms ofRealHeight
#print axioms interval_bound
#print axioms coprime_interval_bound
end CoprimeHeightBlocks
