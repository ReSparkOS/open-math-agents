import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-! Prime supply, modulus bounds and the cyclic realization of the product law. -/

namespace CubicSiftCrtWitnessAudit
open Finset
noncomputable section

theorem prime_supply (D : ℕ) : ∃ q : Fin D → ℕ, Function.Injective q ∧
    ∀ i, Nat.Prime (q i) ∧ 11 ≤ q i ∧ Nat.Coprime 3 (q i) := by
  classical
  induction D with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ D ih =>
    obtain ⟨q,hq,h⟩ := ih
    obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (max 11 ((univ.sup q)+1))
    have hbig : 11 ≤ r := (le_max_left _ _).trans hr
    have habove : ∀ i, q i < r := by
      intro i
      have hs : q i ≤ univ.sup q := le_sup (mem_univ i)
      have hr' := (le_max_right 11 ((univ.sup q)+1)).trans hr
      omega
    refine ⟨Fin.cons r q, Fin.cons_injective_of_injective ?_ hq, ?_⟩
    · rintro ⟨i,hi⟩
      exact (habove i).ne hi
    · refine Fin.cases ?_ (fun i => ?_)
      · exact ⟨hp,hbig,(Nat.coprime_primes (by decide : Nat.Prime 3) hp).2 (by omega)⟩
      · exact h i

private def consRing {D : ℕ} (A : Fin (D+1) → Type*) [∀ i, Semiring (A i)] :
    A 0 × (∀ i : Fin D, A i.succ) ≃+* (∀ i, A i) where
  toEquiv := Fin.consEquiv A
  map_mul' := by intro x y; ext i; refine Fin.cases (by rfl) (fun j => by rfl) i
  map_add' := by intro x y; ext i; refine Fin.cases (by rfl) (fun j => by rfl) i

def crt_ring {D : ℕ} (q : Fin D → ℕ) (hq : Function.Injective q) (hp : ∀ i, Nat.Prime (q i)) :
    ZMod (∏ i, q i) ≃+* (∀ i, ZMod (q i)) := by
  induction D with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact RingEquiv.ofUnique
  | succ D ih =>
    let r (i : Fin D) := q i.succ
    have hi : Function.Injective r := hq.comp (Fin.succ_injective D)
    have hcop : Nat.Coprime (q 0) (∏ i, r i) :=
      Nat.coprime_prod_right_iff.mpr fun i _ =>
        (Nat.coprime_primes (hp 0) (hp i.succ)).2 (hq.ne (Fin.succ_ne_zero i).symm)
    exact (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).trans
      ((ZMod.chineseRemainder hcop).trans
        (((RingEquiv.refl _).prodCongr (ih r hi (fun i => hp i.succ))).trans
          (consRing (fun i => ZMod (q i)))))

theorem product_odd {D : ℕ} (q : Fin D → ℕ) (hp : ∀ i, Nat.Prime (q i))
    (hb : ∀ i, 11 ≤ q i) : Odd (∏ i, q i) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Fin.prod_univ_succ]
    exact ((hp 0).odd_of_ne_two (by have := hb 0; omega)).mul
      (ih (fun i => q i.succ) (fun i => hp i.succ) (fun i => hb i.succ))

theorem product_lower {D : ℕ} (q : Fin D → ℕ) (hb : ∀ i, 11 ≤ q i) :
    11^D ≤ ∏ i, q i := by
  calc
    _ = ∏ _ : Fin D, 11 := by simp
    _ ≤ _ := prod_le_prod' fun i _ => hb i

def ambient_ring {D : ℕ} (q : Fin D → ℕ) (hq : Function.Injective q) (hp : ∀ i, Nat.Prime (q i))
    (h3 : ∀ i, Nat.Coprime 3 (q i)) :
    ZMod ((∏ i, q i)*3) ≃+* (∀ i, ZMod (q i)) × ZMod 3 :=
  (ZMod.chineseRemainder (Nat.coprime_prod_left_iff.mpr (fun i _ => (h3 i).symm))).trans
    ((crt_ring q hq hp).prodCongr (RingEquiv.refl _))

theorem ambient_odd {D : ℕ} (q : Fin D → ℕ) (hp : ∀ i, Nat.Prime (q i))
    (hb : ∀ i, 11 ≤ q i) : Odd ((∏ i, q i)*3) :=
  (product_odd q hp hb).mul (by decide : Odd (3:ℕ))

/-- Raw progression sums agree under every finite additive isomorphism. -/
theorem progression_transport {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (f : H → ℝ) :
    (∑ x : G, ∑ t : G, f (e (x-t))*f (e x)*f (e (x+t))) =
      ∑ y : H, ∑ s : H, f (y-s)*f y*f (y+s) := by
  simp only [map_sub,map_add]
  have inner (x : G) : (∑ t : G, f (e x-e t)*f (e x)*f (e x+e t)) =
      ∑ s : H, f (e x-s)*f (e x)*f (e x+s) :=
    e.toEquiv.sum_comp (fun s => f (e x-s)*f (e x)*f (e x+s))
  simp_rw [inner]
  exact e.toEquiv.sum_comp (fun y => ∑ s : H, f (y-s)*f y*f (y+s))

end
end CubicSiftCrtWitnessAudit

#print axioms CubicSiftCrtWitnessAudit.prime_supply
#print axioms CubicSiftCrtWitnessAudit.crt_ring
#print axioms CubicSiftCrtWitnessAudit.ambient_ring
#print axioms CubicSiftCrtWitnessAudit.ambient_odd
#print axioms CubicSiftCrtWitnessAudit.product_lower
#print axioms CubicSiftCrtWitnessAudit.progression_transport
