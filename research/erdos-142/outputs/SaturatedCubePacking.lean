import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! Binary cube components in a genuine integer cap have globally disjoint
ternary expansions. Centers are any type; no independence of d is assumed. -/
namespace SaturatedCubePacking

def value {s n : ℕ} (d : Fin s → ℤ) (u : Fin s → Fin n) : ℤ :=
  ∑ i, d i*(u i : ℤ)

private theorem digits (u v : Fin 3) :
    ∃ a b c : Fin 2, (u:ℤ)-v=(b:ℤ)+b-a-c := by decide +revert

theorem global_injective {G : Type*} {s : ℕ} {d : Fin s → ℤ} {t : G→ℤ}
    {A : Set ℤ} (free : ThreeAPFree A)
    (full : ∀ g (u : Fin s → Fin 2), t g+value d u∈A)
    (binary : Function.Injective (fun p : G × (Fin s→Fin 2) => t p.1+value d p.2)) :
    Function.Injective (fun p : G × (Fin s→Fin 3) => t p.1+value d p.2) := by
  intro ⟨g,u⟩ ⟨h,v⟩ eq
  change t g+value d u=t h+value d v at eq
  choose a b c rep using fun i => digits (u i) (v i)
  have rel : value d u-value d v=value d b+value d b-value d a-value d c := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl
      (fun i _ => congrArg (fun z : ℤ => d i*z) (rep i))
    simpa only [value,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] using hh
  have row : (t g+value d a)+(t h+value d c)=(t g+value d b)+(t g+value d b) := by
    linarith only [rel,eq]
  have ab := free (full g a) (full g b) (full h c) row
  have bc : t g+value d b=t h+value d c := by linarith only [ab,row]
  have iab : (g,a)=(g,b) := binary (show t g+value d a=t g+value d b from ab)
  have ibc : (g,b)=(h,c) := binary (show t g+value d b=t h+value d c from bc)
  obtain ⟨gh,ab'⟩ := Prod.mk.inj iab
  obtain ⟨gh',bc'⟩ := Prod.mk.inj ibc
  refine Prod.ext gh' (funext (fun i => ?_))
  have hi := rep i
  rw [ab',bc'] at hi
  apply Fin.ext
  change (u i).val=(v i).val
  omega

/-- Sharp ambient-interval bound. The total size of the ternary thickenings
is at most the original integer interval length plus the sum of directions. -/
theorem sharp_interval {G : Type*} [Fintype G] {s N : ℕ} {steps : Fin s → ℕ}
    {t : G→ℤ} {A : Set ℤ} (free : ThreeAPFree A) (box : ∀ z ∈ A, 0≤z ∧ z<N)
    (full : ∀ g (u : Fin s → Fin 2), t g+value (fun i => (steps i:ℤ)) u∈A)
    (binary : Function.Injective (fun p : G × (Fin s→Fin 2) =>
      t p.1+value (fun i => (steps i:ℤ)) p.2)) :
    Fintype.card G*3^s≤N+∑i,steps i := by
  classical
  let d : Fin s→ℤ := fun i => steps i
  let S : ℕ := ∑ i, steps i
  have comb := global_injective free full binary
  have vs : ∑ i, d i=(S:ℤ) := by simp [d,S]
  have zero (g : G) : 0≤t g := by
    have h := (box _ (full g (fun _ => 0))).1
    simpa [value] using h
  have top (g : G) : t g+(S:ℤ)<N := by
    have h := (box _ (full g (fun _ => 1))).2
    simpa [value,S] using h
  have extent (u : Fin s→Fin 3) : 0≤value d u ∧ value d u≤2*(S:ℤ) := by
    unfold value
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    · rw [←vs,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h₂ : (u i:ℤ)≤2 := by have := (u i).isLt; omega
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg (steps i))
  let f (p : G × (Fin s→Fin 3)) : Fin (N+S) :=
    ⟨(t p.1+value d p.2).toNat, by have ht := top p.1; have hz := zero p.1; obtain ⟨lo,u⟩ := extent p.2; omega⟩
  have inj : Function.Injective f := by
    intro p q h
    have hf := congrArg Fin.val h
    change (t p.1+value d p.2).toNat=(t q.1+value d q.2).toNat at hf
    apply comb
    change t p.1+value d p.2=t q.1+value d q.2
    have hp := add_nonneg (zero p.1) (extent p.2).1
    have hq := add_nonneg (zero q.1) (extent q.2).1
    omega
  simpa [Fintype.card_prod,Fintype.card_fun,S] using Fintype.card_le_of_injective f inj

#print axioms global_injective
#print axioms sharp_interval
end SaturatedCubePacking
