import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! Ordered differences in the cyclic group of order 3^n of two length-n
binary digit vectors, interpreted in base three. Digits are least significant first. -/
namespace CyclicTernaryDifferenceCounts
open scoped BigOperators

def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

instance instBitsFintype (n : ℕ) : Fintype (Bits n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Bool × Bits n))

def bit (b : Bool) : ℤ := if b then 1 else 0

def value : (n : ℕ) → Bits n → ℤ
  | 0, _ => 0
  | n+1, (b,x) => bit b + 3 * value n x

/-- The normalized balanced digit belongs to {-1,0,1}. -/
def digit (t : ℤ) : ℤ := if t % 3 = 2 then -1 else t % 3
def tail (t : ℤ) : ℤ := (t+1)/3

theorem balanced_step (t : ℤ) : t = digit t + 3*tail t := by
  unfold digit tail
  split <;> omega

def zeroDigits : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, t => (if digit t = 0 then 1 else 0) + zeroDigits n (tail t)

/-- Each ordered pair is counted once if its integer difference has the designated residue. -/
def orderedDifferences (n : ℕ) (t : ℤ) : ℕ :=
  ∑ u : Bits n, ∑ v : Bits n,
    if value n u - value n v ≡ t [ZMOD (3:ℤ)^n] then 1 else 0

private theorem split_row (e z t m : ℤ) (he₁ : -1 ≤ e) (he₂ : e ≤ 1) :
    (e+3*z ≡ t [ZMOD 3*m]) ↔ e=digit t ∧ z ≡ tail t [ZMOD m] := by
  have decomp := balanced_step t
  constructor
  · intro h
    have low := h.of_dvd (dvd_mul_right 3 m)
    change (e+3*z)%3=t%3 at low
    have same : e=digit t := by unfold digit; split <;> omega
    refine ⟨same,?_⟩
    have h' : e+3*z ≡ e+3*tail t [ZMOD 3*m] := by
      rwa [show e+3*tail t=t by omega]
    exact (Int.ModEq.add_left_cancel' e h').mul_left_cancel' (by decide : (3:ℤ)≠0)
  · rintro ⟨same,right⟩
    have h' : e+3*z ≡ e+3*tail t [ZMOD 3*m] := (right.mul_left' (c:=3)).add_left e
    rwa [show e+3*tail t=t by omega] at h'

private theorem digit_row (a b : Bool) (x y t : ℤ) (n : ℕ) :
    (bit a+3*x-(bit b+3*y) ≡ t [ZMOD (3:ℤ)^(n+1)]) ↔
      bit a-bit b=digit t ∧ x-y ≡ tail t [ZMOD (3:ℤ)^n] := by
  rw [pow_succ',show bit a+3*x-(bit b+3*y)=(bit a-bit b)+3*(x-y) by ring]
  apply split_row <;> cases a <;> cases b <;> decide

private theorem count_succ (n : ℕ) (t : ℤ) :
    orderedDifferences (n+1) t =
      (if digit t=0 then 2 else 1)*orderedDifferences n (tail t) := by
  have dg : digit t = -1 ∨ digit t=0 ∨ digit t=1 := by
    unfold digit
    split <;> omega
  unfold orderedDifferences
  change (∑ u : Bool × Bits n, ∑ v : Bool × Bits n,
    if bit u.1+3*value n u.2-(bit v.1+3*value n v.2) ≡ t [ZMOD (3:ℤ)^(n+1)]
      then 1 else 0) = _
  simp only [digit_row, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases dg with h | h | h <;>
    simp [h, bit, two_mul]

theorem count_formula (n : ℕ) (t : ℤ) :
    orderedDifferences n t = 2 ^ zeroDigits n t := by
  induction n generalizing t with
  | zero =>
    change (∑ _ : Unit, ∑ _ : Unit, if (0:ℤ)-0 ≡ t [ZMOD 1] then 1 else 0) = 1
    simp [Int.ModEq]
  | succ n ih =>
    rw [count_succ, ih,zeroDigits,pow_add]
    split <;> simp

/-- Different binary words give different points of the cyclic group. -/
theorem value_mod_injective (n : ℕ) (u v : Bits n)
    (h : value n u ≡ value n v [ZMOD (3:ℤ)^n]) : u=v := by
  induction n with
  | zero => exact Subsingleton.elim (α:=Unit) u v
  | succ n ih =>
    obtain ⟨a,x⟩ := u
    obtain ⟨b,y⟩ := v
    have hz := h.sub_right (value (n+1) (b,y))
    rw [sub_self] at hz
    obtain ⟨ab,xy⟩ := (digit_row a b (value n x) (value n y) 0 n).1 hz
    have same : a=b := by cases a <;> cases b <;> norm_num [bit,digit] at *
    have hxy := xy.add_right (value n y)
    simp [tail] at hxy
    exact Prod.ext same (ih x y hxy)

#print axioms balanced_step
#print axioms value_mod_injective
#print axioms count_formula
end CyclicTernaryDifferenceCounts
