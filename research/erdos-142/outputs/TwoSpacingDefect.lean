import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

/-! Local, integer-valued dual for two forbidden three-term progression spacings. -/

namespace TwoSpacingDefect

open Finset

def block (h : ℕ → ℤ) (i n : ℕ) : ℤ := ∑ t ∈ range n, h (i+t)

theorem block_add (h : ℕ → ℤ) (i n m : ℕ) :
    block h i (n+m) = block h i n + block h (i+n) m := by
  simp [block, Finset.sum_range_add, Nat.add_assoc]

theorem block_three (h : ℕ → ℤ) (i : ℕ) :
    block h i 3 = h i + h (i+1) + h (i+2) := by
  simp [block, Finset.sum_range_succ]

theorem blocks_lower (h : ℕ → ℤ)
    (cover : ∀ i, 1 ≤ h i + h (i+1) + h (i+2)) (i j : ℕ) :
    (j : ℤ) ≤ block h i (3*j) := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [Nat.mul_succ, block_add, block_three]
    have := cover (i+3*j)
    push_cast
    omega

def excess (h : ℕ → ℤ) (i a : ℕ) : ℤ := h i + h (i+a) + h (i+2*a) - 1

/-- A boundary rise over k groups of three steps is paid by local excesses. -/
theorem rise_le (h : ℕ → ℤ) (a : ℕ) (ex : ∀ t, 0 ≤ excess h t a)
    (n k : ℕ) : max 0 (h (n+3*k*a)-h n) ≤
    ∑ t ∈ range k, excess h (n+(3*t+1)*a) a := by
  have bound (m : ℕ) : h (n+3*m*a)-h n ≤
      ∑ t ∈ range m, excess h (n+(3*t+1)*a) a := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have d := ex (n+3*m*a)
      have ident : h (n+3*(m+1)*a)-h (n+3*m*a) =
          excess h (n+(3*m+1)*a) a-excess h (n+3*m*a) a := by
        unfold excess
        ring_nf
      omega
  exact max_le (Finset.sum_nonneg fun t _ => ex _) (bound k)

theorem block_two (h : ℕ → ℤ) (pos : ∀ n, 0 ≤ h n)
    (cover : ∀ i, 1 ≤ h i + h (i+1) + h (i+2)) (j : ℕ) :
    (j : ℤ)+1 ≤ block h 0 (3*j+2) + max 0 (h (3*j+2)-h 0) := by
  have left : block h 0 (3*j+2) = h 0 + h 1 + block h 2 (3*j) := by
    rw [Nat.add_comm (3*j) 2, block_add]
    simp [block, Finset.sum_range_succ]
  have right : block h 0 (3*j+2) = block h 0 (3*j) + h (3*j) + h (3*j+1) := by
    rw [block_add]
    simp [block, Finset.sum_range_succ, add_assoc]
  have l := blocks_lower h cover 2 j
  have r := blocks_lower h cover 0 j
  have c := cover (3*j)
  have p := pos 1
  have p' := pos 0
  have p'' := pos (3*j)
  have p''' := pos (3*j+1)
  omega

theorem block_one (h : ℕ → ℤ) (pos : ∀ n, 0 ≤ h n)
    (cover : ∀ i, 1 ≤ h i + h (i+1) + h (i+2)) (j : ℕ) :
    (j : ℤ)+1 ≤ block h 0 (3*j+1) +
      max 0 (h (3*j+1)-h 0) + max 0 (h (3*j+2)-h 1) := by
  cases j with
  | zero =>
    have c := cover 0
    have p := pos 0
    have p' := pos 1
    have p'' := pos 2
    simp [block] at *
    omega
  | succ j =>
    let t := 3*j
    change (↑(j+1) : ℤ)+1 ≤ block h 0 (3*(j+1)+1) +
       max 0 (h (3*(j+1)+1)-h 0) + max 0 (h (3*(j+1)+2)-h 1)
    have a : 3*(j+1)+1 = t+4 := by dsimp [t]; omega
    have b : 3*(j+1)+2 = t+5 := by dsimp [t]; omega
    rw [a,b]
    have left : block h 0 (t+4) = h 0 + block h 1 (3*(j+1)) := by
      rw [show t+4=1+3*(j+1) by dsimp [t]; omega, block_add]; simp [block]
    have right : block h 0 (t+4) = block h 0 (3*(j+1)) + h (t+3) := by
      rw [show t+4=3*(j+1)+1 by dsimp [t]; omega, block_add]
      simp [block, t, Nat.mul_succ]
    have mid : block h 0 (t+4) =
        h 0 + h 1 + block h 2 t + h (t+2) + h (t+3) := by
      rw [show t+4=(2+t)+2 by omega, block_add, block_add]
      simp [block, Finset.sum_range_succ, Nat.add_comm 2 t, add_assoc]
    have l := blocks_lower h cover 1 (j+1)
    have r := blocks_lower h cover 0 (j+1)
    have m := blocks_lower h cover 2 j
    change (j:ℤ) ≤ block h 2 t at m
    have c := cover (t+2)
    have d := cover (t+3)
    change 1 ≤ h (t+2) + h (t+3) + h (t+4) at c
    change 1 ≤ h (t+3) + h (t+4) + h (t+5) at d
    have p := pos 0
    have p' := pos 1
    have p'' := pos (t+2)
    have p''' := pos (t+3)
    have p4 := pos (t+4)
    have p5 := pos (t+5)
    push_cast at *
    omega

#print axioms TwoSpacingDefect.rise_le
#print axioms TwoSpacingDefect.block_one
#print axioms TwoSpacingDefect.block_two

/-- Pointwise certificate (2), simultaneously for the two normalized residue cases. -/
theorem pointwise (h : ℕ → ℤ) (pos : ∀ i, 0 ≤ h i)
    (n a b j k s : ℕ) (hb : b=3*k)
    (types : (a=3*j+1 ∧ s=2) ∨ (a=3*j+2 ∧ s=1))
    (ea : ∀ i, 0 ≤ excess h i a) (eb : ∀ i, 0 ≤ excess h i b) :
    (j:ℤ)+1 ≤ block (fun i => h (n+i*b)) 0 a +
        ∑ u ∈ range s, ∑ t ∈ range k, excess h (n+u*b+(3*t+1)*a) a := by
  let f (i : ℕ) := h (n+i*b)
  have fp (i) : 0 ≤ f i := pos _
  have fc (i) : 1 ≤ f i + f (i+1) + f (i+2) := by
    have g := eb (n+i*b)
    unfold excess at g
    dsimp [f]
    rw [show n+(i+1)*b=n+i*b+b by ring,show n+(i+2)*b=n+i*b+2*b by ring]
    omega
  have rise (u) : max 0 (f (u+a)-f u) ≤
      ∑ t ∈ range k, excess h (n+u*b+(3*t+1)*a) a := by
    have g := rise_le h a ea (n+u*b) k
    rw [show n+u*b+3*k*a=n+(u+a)*b by rw [hb]; ring] at g
    exact g
  have localBound : (j:ℤ)+1 ≤ block f 0 a +
      ∑ u ∈ range s, max 0 (f (u+a)-f u) := by
    rcases types with ⟨ha,hs⟩ | ⟨ha,hs⟩
    · subst a
      subst s
      simp only [sum_range_succ, sum_range_zero, zero_add]
      rw [show 1+(3*j+1)=3*j+2 by omega]
      linarith [block_one f fp fc j]
    · subst a
      subst s
      simpa only [sum_range_one, zero_add] using block_two f fp fc j
  exact localBound.trans (add_le_add_right (sum_le_sum fun u _ => rise u) _)

#print axioms TwoSpacingDefect.pointwise

end TwoSpacingDefect




