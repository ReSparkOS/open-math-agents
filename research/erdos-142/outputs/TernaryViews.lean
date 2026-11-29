import Mathlib.Tactic

/-! A large set can evade any fixed finite list of carry-free ternary
representations tested for coordinatewise progressions. -/

namespace TernaryViews

abbrev Word (d : ℕ) := Fin d → Fin 3

def middleDigits {d : ℕ} (x : Word d) : Finset (Fin d) :=
  Finset.univ.filter fun i => x i = 1

def IsMidpoint {d : ℕ} (x y z : Word d) : Prop :=
  ∀ i, (x i).val + (z i).val = 2*(y i).val

theorem middle_count_increases {d : ℕ} {x y z : Word d}
    (eqn : IsMidpoint x y z) (hne : x ≠ y) :
    (middleDigits x).card < (middleDigits y).card := by
  have sub : middleDigits x ⊆ middleDigits y := by
    intro i hi
    have h := eqn i
    have hx := (Finset.mem_filter.mp hi).2
    rw [hx] at h
    change 1 + (z i).val = 2 * (y i).val at h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
    change (y i).val = 1
    have := (z i).isLt
    omega
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using hne
  have hval : (x i).val ≠ (y i).val := fun he => hi (Fin.ext he)
  have hx := (x i).isLt
  have hy := (y i).isLt
  have hz := (z i).isLt
  have he := eqn i
  have yi : y i = 1 := Fin.ext (show (y i).val = 1 by omega)
  have yes : i ∈ middleDigits y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yi⟩
  have no : i ∉ middleDigits x := fun hh => hi (((Finset.mem_filter.mp hh).2).trans yi.symm)
  exact Finset.card_lt_card (lt_of_le_of_ne sub (fun e => no (e ▸ yes)))

def countCode {d : ℕ} (x : Word d) : Fin (d+1) :=
  ⟨(middleDigits x).card, by
    have h := Finset.card_le_univ (middleDigits x)
    simpa using Nat.lt_succ_of_le h⟩

/-- A simultaneous obstruction on any finite ground set. The maps may even
fail to be bijections: a detected progression must have distinct images. -/
theorem many_views {U : Type*} [Fintype U] [DecidableEq U] {d k : ℕ}
    (view : Fin k → U → Word d) :
    ∃ A : Finset U, Fintype.card U ≤ (d+1)^k * A.card ∧
      ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
        IsMidpoint (view i x) (view i y) (view i z) → view i x = view i y := by
  classical
  let code : U → (Fin k → Fin (d+1)) := fun x i => countCode (view i x)
  let size (p : Fin k → Fin (d+1)) := (Finset.univ.filter fun x => code x = p).card
  obtain ⟨p, _, best⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  refine ⟨Finset.univ.filter (fun x => code x = p), ?_, ?_⟩
  · calc
      Fintype.card U = ∑ q, size q :=
        Finset.card_eq_sum_card_fiberwise (f:=code) (s:=Finset.univ) (t:=Finset.univ)
          (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _q : Fin k → Fin (d+1), size p := Finset.sum_le_sum best
      _ = _ := by simp [size]
  · intro i x hx y hy z _ eqn
    by_contra ne
    have grow := middle_count_increases eqn ne
    have eqCode := ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
    have ei := congrArg Fin.val (congrFun eqCode i)
    exact (Nat.ne_of_lt grow) ei

#print axioms many_views
end TernaryViews
