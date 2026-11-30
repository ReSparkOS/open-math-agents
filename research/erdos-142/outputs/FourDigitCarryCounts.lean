import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod

/-! Exact local transition ceilings for three progression-free base-four digit sets. -/
namespace FourDigitCarryCounts

abbrev Mask := Fin 16

def has (s : Mask) (i : Nat) : Bool := s.val.testBit i

def cap (s : Mask) : Bool :=
  !(has s 0 && has s 1 && has s 2) && !(has s 1 && has s 2 && has s 3)

def cover : Fin 3 → Mask := ![6, 11, 13]

def sub (s t : Mask) : Prop := ∀ i : Fin 4, has s i.val = true → has t i.val = true

instance (s t : Mask) : Decidable (sub s t) := by unfold sub; infer_instance

theorem classification (s : Mask) :
    cap s = true → ∃ j : Fin 3, sub s (cover j) := by
  revert s
  decide

abbrev digits := Fin 4 × Fin 4

def valid (s t u : Mask) (p r : Fin 2) (z : digits) : Prop :=
  has s z.1.val = true ∧ has t z.2.val = true ∧
  let total := z.1.val + z.2.val + p.val
  total / 4 = r.val ∧ has u (total % 4) = true

instance (s t u : Mask) (p r : Fin 2) (z : digits) : Decidable (valid s t u p r z) := by
  unfold valid; infer_instance

def pairs (s t u : Mask) (p r : Fin 2) : Finset digits :=
  Finset.univ.filter (valid s t u p r)

theorem mono {s t u S T U : Mask} (hs : sub s S) (ht : sub t T) (hu : sub u U)
    (p r : Fin 2) : pairs s t u p r ⊆ pairs S T U p r := by
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs z.1 h.1, ht z.2 h.2.1,
    h.2.2.1, hu ⟨_, Nat.mod_lt _ (by decide : 0 < 4)⟩ h.2.2.2⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem covers_bound : ∀ (i j k : Fin 3) (p r : Fin 2),
    (pairs (cover i) (cover j) (cover k) p r).card ≤ (if p = r then 5 else 3) := by
  decide

theorem transition_bound {s t u : Mask} (hs : cap s = true) (ht : cap t = true)
    (hu : cap u = true) (p r : Fin 2) :
    (pairs s t u p r).card ≤ (if p = r then 5 else 3) := by
  obtain ⟨i, hi⟩ := classification s hs
  obtain ⟨j, hj⟩ := classification t ht
  obtain ⟨k, hk⟩ := classification u hu
  exact (Finset.card_le_card (mono hi hj hk p r)).trans (covers_bound i j k p r)

theorem attained :
    (pairs 11 11 11 0 0).card = 5 ∧ (pairs 6 13 11 0 1).card = 3 ∧
    (pairs 13 13 13 1 1).card = 5 ∧ (pairs 6 11 13 1 0).card = 3 := by decide

#print axioms transition_bound
#print axioms attained
end FourDigitCarryCounts
