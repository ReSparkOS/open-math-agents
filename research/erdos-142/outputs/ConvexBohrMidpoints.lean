import Mathlib.Tactic

/-! A progression-free inverse image of a union of s convex sets under r modular
coordinates has at most s·2^(r+1) integer points in any interval. -/
namespace ConvexBohrMidpoints
noncomputable section

def phase {r : ℕ} (freq β : Fin r → ℝ) (x : ℤ) (i : Fin r) : ℝ :=
  Int.fract (freq i*x+β i)

private def parity (x : ℤ) : Fin 2 := ⟨(x%2).toNat,by omega⟩

private theorem same_parity {x z : ℤ} (h : parity x=parity z) : x%2=z%2 := by
  have eq := congrArg Fin.val h
  change (x%2).toNat=(z%2).toNat at eq
  omega

private theorem fract_mid {u v : ℝ} (h : parity ⌊u⌋=parity ⌊v⌋) :
    Int.fract ((u+v)/2)=(Int.fract u+Int.fract v)/2 := by
  let k := (⌊u⌋+⌊v⌋)/2
  have fk : ⌊u⌋+⌊v⌋=2*k := by have := same_parity h; dsimp [k]; omega
  have eq : (u+v)/2 = (Int.fract u+Int.fract v)/2 + k := by
    have cast : (⌊u⌋:ℝ)+(⌊v⌋:ℝ)=2*(k:ℝ) := by exact_mod_cast fk
    linarith only [cast,Int.floor_add_fract u,Int.floor_add_fract v]
  rw [eq,Int.fract_add_intCast,Int.fract_eq_self]
  exact ⟨by linarith [Int.fract_nonneg u,Int.fract_nonneg v],
    by linarith [Int.fract_lt_one u,Int.fract_lt_one v]⟩

theorem card_bound {r s : ℕ} (freq β : Fin r → ℝ) (K : Fin s → Set (Fin r → ℝ))
    (cv : ∀ j, Convex ℝ (K j)) (A : Finset ℤ) (lo hi : ℤ)
    (box : ∀ x ∈ A, lo≤x ∧ x≤hi)
    (covered : ∀ x ∈ A, ∃ j, phase freq β x ∈ K j)
    (full : ∀ y, lo≤y → y≤hi → (∃ j, phase freq β y ∈ K j) → y∈A)
    (free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=z) :
    A.card ≤ s*2^(r+1) := by
  classical
  let component (x : A) : Fin s := Classical.choose (covered x x.property)
  have mem (x : A) : phase freq β x ∈ K (component x) :=
    Classical.choose_spec (covered x x.property)
  let color (x : A) : Fin s × Fin 2 × (Fin r → Fin 2) :=
    (component x, parity x, fun i => parity ⌊freq i*(x:ℤ)+β i⌋)
  have inj : Function.Injective color := by
    intro x z hc
    have c : component x=component z := congrArg Prod.fst hc
    have par : parity x=parity z := congrArg (fun p => p.2.1) hc
    have bits (i : Fin r) : parity ⌊freq i*(x:ℤ)+β i⌋=parity ⌊freq i*(z:ℤ)+β i⌋ :=
      congrArg (fun p => p.2.2 i) hc
    let y : ℤ := ((x:ℤ)+(z:ℤ))/2
    have mid : (x:ℤ)+(z:ℤ)=2*y := by have := same_parity par; dsimp [y]; omega
    have midR : (x:ℝ)+(z:ℝ)=2*(y:ℝ) := by exact_mod_cast mid
    have image : phase freq β y =
        (1/2:ℝ) • phase freq β x + (1/2:ℝ) • phase freq β z := by
      funext i
      change Int.fract (freq i*y+β i)=
        (1/2)*Int.fract (freq i*(x:ℤ)+β i)+(1/2)*Int.fract (freq i*(z:ℤ)+β i)
      rw [show freq i*(y:ℝ)+β i=((freq i*(x:ℝ)+β i)+(freq i*(z:ℝ)+β i))/2 by
        linear_combination -(freq i/2)*midR,fract_mid (bits i)]
      ring
    have inside : phase freq β y ∈ K (component x) := by
      rw [image]
      exact cv _ (mem x) (c.symm ▸ mem z) (by norm_num) (by norm_num) (by norm_num)
    have bx := box x x.property
    have bz := box z z.property
    have ys := full y (by omega) (by omega) ⟨_,inside⟩
    exact Subtype.ext (free x x.property y ys z z.property mid)
  have h := Fintype.card_le_of_injective color inj
  simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

#print axioms card_bound
end
end ConvexBohrMidpoints
