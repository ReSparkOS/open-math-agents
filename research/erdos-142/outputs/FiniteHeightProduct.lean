import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A finite progression-free product level from a bounded integer height
on an alphabet. The alphabet itself is allowed to contain progressions. -/
namespace FiniteHeightProduct

variable {G : Type*} [AddCommGroup G]
noncomputable section

def weight (w : G→ℕ) {k : ℕ} (x : Fin k → G) : ℕ := ∑ i, w (x i)

def words (D : Finset G) (k : ℕ) : Finset (Fin k → G) :=
  Fintype.piFinset (fun _ => D)

def level (D : Finset G) (w : G→ℕ) (k s : ℕ) : Finset (Fin k → G) :=
  (words D k).filter (fun x => weight w x=s)

theorem level_free (D : Finset G) (w : G→ℕ)
    (double : Function.Injective (fun x : G => x+x))
    (gain : ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*w y<w x+w z)
    (k s : ℕ) : ThreeAPFree (level D w k s:Set (Fin k → G)) := by
  intro x hx y hy z hz row
  obtain ⟨xd,xs⟩ := Finset.mem_filter.mp hx
  obtain ⟨yd,ys⟩ := Finset.mem_filter.mp hy
  obtain ⟨zd,zs⟩ := Finset.mem_filter.mp hz
  have eqn (i : Fin k) : x i+z i=y i+y i := congrFun row i
  have less (i : Fin k) (hne : x i≠z i) : 2*w (y i)<w (x i)+w (z i) :=
    gain _ (Fintype.mem_piFinset.mp xd i) _ (Fintype.mem_piFinset.mp yd i) _
      (Fintype.mem_piFinset.mp zd i) (eqn i) hne
  have weak (i : Fin k) : 2*w (y i)≤w (x i)+w (z i) := by
    by_cases eq : x i=z i
    · have h := eqn i
      rw [←eq] at h
      rw [←double h,←eq]; omega
    · exact (less i eq).le
  funext i
  by_contra ne
  have neq : x i≠z i := by
    intro eq
    have h := eqn i
    rw [←eq] at h
    exact ne (double h)
  have sum := Finset.sum_lt_sum (fun j _ => weak j)
    ⟨i,Finset.mem_univ i,less i neq⟩
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at sum
  change 2*weight w y<weight w x+weight w z at sum
  omega

/-- Exact finite pigeonhole bound, without divisibility restrictions or
rounding. The result also covers an empty alphabet and the zeroth power. -/
theorem exists_cap (D : Finset G) (w : G→ℕ) (U : ℕ) (cap : ∀x∈D, w x≤U)
    (double : Function.Injective (fun x : G => x+x))
    (gain : ∀ x∈D, ∀ y∈D, ∀ z∈D, x+z=y+y → x≠z → 2*w y<w x+w z)
    (k : ℕ) :
    ∃ s≤k*U, ThreeAPFree (level D w k s:Set (Fin k → G)) ∧
      D.card^k≤(k*U+1)*(level D w k s).card := by
  classical
  let W := words D k
  let T := Finset.range (k*U+1)
  have into : (W:Set (Fin k → G)).MapsTo (weight w) T := by
    intro x hx
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin k) _ => cap _ (Fintype.mem_piFinset.mp hx i))
    have bound : weight w x≤k*U := by simpa [weight] using sum
    exact Finset.mem_range.mpr (by omega)
  have nonempty : T.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨s,hs,big⟩ := T.exists_max_image (fun j => (level D w k j).card) nonempty
  refine ⟨s,Nat.le_of_lt_succ (Finset.mem_range.mp hs),level_free D w double gain k s,?_⟩
  have count : W.card=∑ j∈T, (level D w k j).card := Finset.card_eq_sum_card_fiberwise into
  have ub := Finset.sum_le_sum big
  rw [←count] at ub
  simpa [W,words,T] using ub

#print axioms level_free
#print axioms exists_cap
end
end FiniteHeightProduct
