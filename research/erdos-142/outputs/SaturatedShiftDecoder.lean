import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A signed walk on a translated Boolean cube, decoded as an ordinary midpoint row. -/
namespace SaturatedShiftDecoder

def leftBit (v : ℤ) : ℤ := if v = -1 ∨ v = 1 then 1 else 0
def middleBit (v : ℤ) : ℤ := if 1 ≤ v then 1 else 0

theorem digitDecode {q z : ℤ} (hq : q=0 ∨ q=1) (hz : -1≤z ∧ z≤1) :
    2*middleBit (q+z) - leftBit (q+z) = q+z ∧
    ((leftBit (q+z) = middleBit (q+z)) ↔ (q+z=0 ∨ q+z=1)) := by
  rcases hq with rfl|rfl <;> obtain ⟨_,_⟩ := hz <;> interval_cases z <;> decide

def address {s : ℕ} (d u : Fin s → ℤ) : ℤ := ∑ i, u i*d i

theorem physicalDecode {s : ℕ} (d q z : Fin s → ℤ) (t : ℤ)
    (hq : ∀ i, q i=0 ∨ q i=1) (hz : ∀ i, -1≤z i ∧ z i≤1) :
    (t+address d (fun i => leftBit (q i+z i))) + (t+address d q+address d z) =
      (t+address d (fun i => middleBit (q i+z i))) +
      (t+address d (fun i => middleBit (q i+z i))) := by
  have dig (i : Fin s) :
      leftBit (q i+z i)*d i + q i*d i + z i*d i =
        middleBit (q i+z i)*d i + middleBit (q i+z i)*d i := by
    linear_combination -(d i) * (digitDecode (hq i) (hz i)).1
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => dig i)
  simp only [Finset.sum_add_distrib] at h
  unfold address
  linarith only [h]

/-- In a progression-free set, any two available decoded vertices decide whether
the queried site is occupied, provided the fibre labels identify distinct sites. -/
theorem occupied_iff {s : ℕ} {A : Set ℤ} {F : Set (Fin s → ℤ)}
    (map : (Fin s → ℤ) → ℤ) (inj : Set.InjOn map F)
    (free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=y)
    {l m : Fin s → ℤ} {w : ℤ} (lf : l∈F) (mf : m∈F)
    (la : map l∈A) (ma : map m∈A) (eqn : map l+w=map m+map m) :
    w∈A ↔ l=m := by
  constructor
  · intro hw
    exact inj lf mf (free _ la _ ma _ hw eqn)
  · intro h
    subst l
    have : w=map m := by linarith only [eqn]
    simpa only [this] using ma

#print axioms digitDecode
#print axioms physicalDecode
#print axioms occupied_iff
end SaturatedShiftDecoder

