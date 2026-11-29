import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-! Transfer three-term-progression-free finite sets between a square grid
and an interval. Coordinates and addition are in the natural numbers. -/

namespace GridScale

def encode (stride : ℕ) (p : ℕ × ℕ) : ℕ := stride * p.1 + p.2

def digits (stride n : ℕ) : ℕ × ℕ := (n / stride, n % stride)

private theorem encode_digits (s n : ℕ) : encode s (digits s n) = n :=
  Nat.div_add_mod _ _

private theorem digits_encode {s : ℕ} {p : ℕ × ℕ} (h : p.2 < s) :
    digits s (encode s p) = p := by
  have hs : 0 < s := by omega
  apply Prod.ext
  · simp [digits, encode, Nat.mul_add_div hs, Nat.div_eq_of_lt h]
  · simp [digits, encode, Nat.mod_eq_of_lt h]

private theorem encode_add (s : ℕ) (p q : ℕ × ℕ) :
    encode s (p + q) = encode s p + encode s q := by
  change s * (p.1 + q.1) + (p.2 + q.2) = (s * p.1 + p.2) + (s * q.1 + q.2)
  ring

theorem interval_to_grid {m : ℕ} (hm : 0 < m) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n < m * m) (hfree : ThreeAPFree (A : Set ℕ)) :
    ∃ G : Finset (ℕ × ℕ), G.card = A.card ∧
      (∀ p ∈ G, p.1 < m ∧ p.2 < m) ∧ ThreeAPFree (G : Set (ℕ × ℕ)) := by
  refine ⟨A.image (digits m), Finset.card_image_of_injective _ ?_, ?_, ?_⟩
  · intro a b h
    simpa only [encode_digits] using congrArg (encode m) h
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(Nat.div_lt_iff_lt_mul hm).2 (hA n hn), Nat.mod_lt n hm⟩
  · intro p hp q hq r hr he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    have eqn := congrArg (encode m) he
    simp only [encode_add, encode_digits] at eqn
    exact congrArg (digits m) (hfree ha hb hc eqn)

theorem grid_to_interval {m : ℕ} (G : Finset (ℕ × ℕ))
    (hG : ∀ p ∈ G, p.1 < m ∧ p.2 < m) (hfree : ThreeAPFree (G : Set (ℕ × ℕ))) :
    ∃ A : Finset ℕ, A.card = G.card ∧
      (∀ n ∈ A, n < 2 * m * m) ∧ ThreeAPFree (A : Set ℕ) := by
  refine ⟨G.image (encode (2*m)), Finset.card_image_iff.mpr ?_, ?_, ?_⟩
  · intro p hp q hq he
    have h₁ := (hG p hp).2
    have h₂ := (hG q hq).2
    simpa only [digits_encode (show p.2 < 2*m by omega),
      digits_encode (show q.2 < 2*m by omega)] using congrArg (digits (2*m)) he
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := hG p hp
    calc encode (2*m) p < 2*m * (p.1+1) := by unfold encode; rw [Nat.mul_succ]; omega
         _ ≤ 2*m*m := Nat.mul_le_mul_left _ h₁
  · intro a ha b hb c hc he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    rw [← encode_add, ← encode_add] at he
    have h₁ := (hG p hp).2
    have h₂ := (hG q hq).2
    have h₃ := (hG r hr).2
    have hpr : (p+r).2 < 2*m := by change p.2 + r.2 < 2*m; omega
    have hqq : (q+q).2 < 2*m := by change q.2 + q.2 < 2*m; omega
    have eqn := congrArg (digits (2*m)) he
    rw [digits_encode hpr, digits_encode hqq] at eqn
    exact congrArg (encode (2*m)) (hfree hp hq hr eqn)

end GridScale
