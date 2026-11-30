import ConvexBohrMidpoints

/-! Count visits away from all lower height boundaries when the full mask is a cap. -/

namespace PooledWindowMidpoints

open ConvexBohrMidpoints
open private parity same_parity fract_mid from ConvexBohrMidpoints

noncomputable section
variable {d s j : ℕ}

def mid (x z : Fin d → ℝ) := (1/2 : ℝ) • x + (1/2 : ℝ) • z

/-- Each deep visit supplies one local chart and one height interval. The local chart
is midpoint-closed and its height error is bounded above and below there. The
interpolant needs only to lie in the full cap, not among its deep points. -/
theorem deep_visit_bound (freq β : Fin d → ℝ) (charts : Fin s → Set (Fin d → ℝ))
    (h : (Fin d → ℝ) → ℝ) (L R : Fin j → ℝ) (δ : ℝ)
    (center : ∀ i, ∀ x ∈ charts i, ∀ z ∈ charts i,
      mid x z ∈ charts i ∧ h x+h z-2*δ ≤ 2*h (mid x z) ∧ 2*h (mid x z) ≤ h x+h z)
    (A D : Finset ℤ) (sub : D ⊆ A) (lo hi : ℤ)
    (box : ∀ n ∈ D, lo ≤ n ∧ n ≤ hi)
    (deep : ∀ n ∈ D, ∃ i t, phase freq β n ∈ charts i ∧
      L t+δ ≤ h (phase freq β n) ∧ h (phase freq β n) < R t)
    (full : ∀ n i t, lo ≤ n → n ≤ hi → phase freq β n ∈ charts i →
      L t ≤ h (phase freq β n) → h (phase freq β n) < R t → n ∈ A)
    (free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=z) :
    D.card ≤ s*j*2^(d+1) := by
  classical
  choose chart band mem margin roof using fun n : D => deep n n.property
  let color (n : D) : Fin s × Fin j × Fin 2 × (Fin d → Fin 2) :=
    (chart n, band n, parity n, fun i => parity ⌊freq i*(n:ℤ)+β i⌋)
  have inj : Function.Injective color := by
    intro x z eqc
    have eqi : chart x = chart z := congrArg Prod.fst eqc
    have eqj : band x = band z := congrArg (fun c => c.2.1) eqc
    have eqp : parity x = parity z := congrArg (fun c => c.2.2.1) eqc
    have eqw (i : Fin d) : parity ⌊freq i*(x:ℤ)+β i⌋ = parity ⌊freq i*(z:ℤ)+β i⌋ :=
      congrArg (fun c => c.2.2.2 i) eqc
    let y : ℤ := ((x:ℤ)+(z:ℤ))/2
    have doubled : (x:ℤ)+(z:ℤ) = 2*y := by have := same_parity eqp; dsimp [y]; omega
    have doubledR : (x:ℝ)+(z:ℝ) = 2*(y:ℝ) := by exact_mod_cast doubled
    have image : phase freq β y = mid (phase freq β x) (phase freq β z) := by
      funext i
      change Int.fract (freq i*y+β i) =
        (1/2)*Int.fract (freq i*(x:ℤ)+β i)+(1/2)*Int.fract (freq i*(z:ℤ)+β i)
      rw [show freq i*(y:ℝ)+β i=((freq i*(x:ℝ)+β i)+(freq i*(z:ℝ)+β i))/2 by
        linear_combination -(freq i/2)*doubledR,fract_mid (eqw i)]
      ring
    obtain ⟨located,lower,upper⟩ :=
      center (chart x) _ (mem x) _ (eqi.symm ▸ mem z)
    rw [←image] at located lower upper
    have zmargin := margin z
    have zroof := roof z
    rw [←eqj] at zmargin zroof
    have bx := box x x.property
    have bz := box z z.property
    have inside := full y (chart x) (band x) (by omega) (by omega) located
      (by linarith [margin x]) (by linarith [roof x])
    exact Subtype.ext (free x (sub x.property) y inside z (sub z.property) doubled)
  have bound := Fintype.card_le_of_injective color inj
  simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound

#print axioms deep_visit_bound

end
end PooledWindowMidpoints
