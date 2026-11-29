import Mathlib.Tactic

/-! The finite capacity and signed-defect statements are explicit inputs,
verified separately by the four DRAT certificates. The potential bound for
arbitrary sequences of blocks is checked here by the Lean kernel. -/
namespace FourDigitCarryPotential

def sign : Bool → ℤ
  | false => -1
  | true => 1

structure Block where
  size : ℕ
  defects : Set ℤ

/-- The count and signed-defect consequences of the four finite certificates.
The reset bound for the opposite sign follows by reflection of all block digits. -/
structure Capacity (b : Block) : Prop where
  maxSize : b.size ≤ 18
  unit : 17 ≤ b.size → ∀ c : Bool, -sign c ∈ b.defects
  wrap : 17 ≤ b.size → ∀ c : Bool, 81*sign c ∈ b.defects
  reset : ∀ c : Bool, (∀ v : Bool, 81*sign v ∉ b.defects) → -sign c ∉ b.defects →
    (∀ v : Bool, 81*sign v-sign c ∉ b.defects) → b.size ≤ 14

/-- Inputs of a step are the signs of attainable nonzero prefix carries.
A nonzero incoming carry may never complete a progression. The output
contains every carry attainable from zero or from an incoming sign. -/
structure Allowed (S : Finset Bool) (b : Block) (T : Finset Bool) : Prop where
  noReturn : ∀ c ∈ S, -sign c ∉ b.defects
  fromZero : ∀ v : Bool, 81*sign v ∈ b.defects → v ∈ T
  fromCarry : ∀ c ∈ S, ∀ v : Bool, 81*sign v-sign c ∈ b.defects → v ∈ T

def weight (S : Finset Bool) : ℕ := if S = ∅ then 16 else 18

theorem one_block {b : Block} {S T : Finset Bool} (h : Capacity b) (e : Allowed S b T) :
    b.size*weight S ≤ 16*weight T := by
  by_cases hs : S=∅
  · by_cases ht : T=∅
    · have bound : b.size ≤ 16 := by
        by_contra! hn
        have mem := e.fromZero false (h.wrap (by omega) false)
        simp [ht] at mem
      simp only [weight, hs, ht, if_true]
      omega
    · simp only [weight, hs, ht, if_true, if_false]
      have := h.maxSize
      omega
  · obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    by_cases ht : T=∅
    · have bound := h.reset c
          (fun v hv => Finset.notMem_empty v (ht ▸ e.fromZero v hv))
          (e.noReturn c hc)
          (fun v hv => Finset.notMem_empty v (ht ▸ e.fromCarry c hc v hv))
      simp only [weight, hs, ht, if_true, if_false]
      omega
    · have bound : b.size ≤ 16 := by
        by_contra! hn
        exact (e.noReturn c hc) (h.unit (by omega) c)
      simp only [weight, hs, ht, if_false]
      omega

inductive Run : Finset Bool → List Block → Finset Bool → Prop
  | nil (S) : Run S [] S
  | cons {S U T} {b : Block} {bs : List Block} :
      Capacity b → Allowed S b U → Run U bs T → Run S (b::bs) T

def sizeProduct (bs : List Block) : ℕ := (bs.map Block.size).prod

theorem telescope {S T : Finset Bool} {bs : List Block} (h : Run S bs T) :
    sizeProduct bs * weight S ≤ 16^bs.length * weight T := by
  induction h with
  | nil S => simp [sizeProduct]
  | @cons S U T b bs cap step rest ih =>
    have first := one_block cap step
    calc
      _ = sizeProduct bs * (b.size * weight S) := by simp [sizeProduct]; ring
      _ ≤ sizeProduct bs * (16 * weight U) := Nat.mul_le_mul_left _ first
      _ = 16 * (sizeProduct bs * weight U) := by ring
      _ ≤ 16 * (16^bs.length * weight T) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [List.length_cons,pow_succ]; ring

/-- For t ≥ 1 blocks with no initial carry, the product has at most
18·16^(t−1) words. Here t−1 is the length of the tail. -/
theorem product_bound {b : Block} {bs : List Block} {T : Finset Bool}
    (h : Run ∅ (b::bs) T) : sizeProduct (b::bs) ≤ 18*16^bs.length := by
  have hw : weight T ≤ 18 := by unfold weight; split <;> decide
  have sum := (telescope h).trans (Nat.mul_le_mul_left _ hw)
  simp only [weight,if_true,List.length_cons,pow_succ] at sum
  omega

#print axioms one_block
#print axioms product_bound
end FourDigitCarryPotential
