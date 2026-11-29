import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

/-! A residue class invisible to three-term-progression tests using two red
points. Red means that the first nonzero one of the lowest k ternary digits
is 1. The two red points are allowed to be different or equal. -/

namespace HiddenStripe

def Red : ℕ → ℕ → Prop
  | 0, _ => False
  | k+1, n => n % 3 = 1 ∨ (n % 3 = 0 ∧ Red k (n/3))

theorem red_incompatible (k a b : ℕ) (ha : Red k a) (hb : Red k b) :
    ¬ ((a+b ≡ 0 [MOD 3^k]) ∨ (a ≡ 2*b [MOD 3^k])) := by
  induction k generalizing a b with
  | zero => exact ha.elim
  | succ k ih =>
    intro h
    have dvd : 3 ∣ 3^(k+1) := ⟨3^k, by rw [pow_succ, Nat.mul_comm]⟩
    have low : (a+b) % 3 = 0 ∨ a % 3 = (2*b) % 3 := by
      rcases h with h | h
      · exact Or.inl (Nat.ModEq.of_dvd dvd h)
      · exact Or.inr (Nat.ModEq.of_dvd dvd h)
    change a%3=1 ∨ (a%3=0 ∧ Red k (a/3)) at ha
    change b%3=1 ∨ (b%3=0 ∧ Red k (b/3)) at hb
    have h₁ : a%3=0 := by omega
    have h₂ : b%3=0 := by omega
    have a' : a = 3*(a/3) := by omega
    have b' : b = 3*(b/3) := by omega
    apply ih (a/3) (b/3) ((ha.resolve_left (by omega)).2) ((hb.resolve_left (by omega)).2)
    rw [pow_succ'] at h
    rcases h with h | h
    · left
      apply Nat.ModEq.mul_left_cancel' (c := 3) (by decide)
      convert h using 1
      omega
    · right
      apply Nat.ModEq.mul_left_cancel' (c := 3) (by decide)
      convert h using 1 <;> omega

theorem hole_avoids_red_pair {k a b z : ℕ} (ha : Red k a) (hb : Red k b)
    (hz : z ≡ 0 [MOD 3^k]) :
    a+b ≠ z+z ∧ a+z ≠ b+b ∧ z+b ≠ a+a := by
  constructor
  · intro e
    apply red_incompatible k a b ha hb
    left
    simpa only [e, Nat.zero_add] using (show z+z ≡ 0+0 [MOD 3^k] from hz.add hz)
  · constructor
    · intro e
      apply red_incompatible k a b ha hb
      right
      calc a ≡ a+z [MOD 3^k] := by simpa using (hz.symm.add_left a)
           _ = 2*b := by omega
    · intro e
      apply red_incompatible k b a hb ha
      right
      calc b ≡ z+b [MOD 3^k] := by simpa using (hz.symm.add_right b)
           _ = 2*a := by omega

def label (shift : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + p.2 + shift

theorem stripe_avoids_red_pair {k shift : ℕ} {p q h : ℕ × ℕ}
    (hp : Red k (label shift p)) (hq : Red k (label shift q))
    (hh : label shift h ≡ 0 [MOD 3^k]) :
    p+q ≠ h+h ∧ p+h ≠ q+q ∧ h+q ≠ p+p := by
  have preserve (x y u v : ℕ × ℕ) (e : x+y=u+v) :
      label shift x + label shift y = label shift u + label shift v := by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp e
    change x.1 + y.1 = u.1 + v.1 at e₁
    change x.2 + y.2 = u.2 + v.2 at e₂
    unfold label
    omega
  obtain ⟨h₁,h₂,h₃⟩ := hole_avoids_red_pair hp hq hh
  exact ⟨fun e => h₁ (preserve _ _ _ _ e), fun e => h₂ (preserve _ _ _ _ e),
    fun e => h₃ (preserve _ _ _ _ e)⟩

#print axioms stripe_avoids_red_pair
end HiddenStripe
