import RefinedRowGeometry

/-! Exact obstruction on mean heights of two finite rays meeting at a fibre jump. -/
namespace FibreShearGrid

private theorem ray (v : ℕ → ℝ) (N : ℕ)
    (conv : ∀ j : ℕ, j+2 ≤ N → 0 ≤ v j + v (j+2) - 2*v (j+1)) :
    (N:ℝ)*(v 1-v 0) ≤ v N-v 0 := by
  have slopes (j : ℕ) (hj : j+1 ≤ N) : v 1-v 0 ≤ v (j+1)-v j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prior := ih (by omega)
      have next := conv j (by omega)
      change v 1-v 0 ≤ v (j+2)-v (j+1)
      linarith
  have sum (j : ℕ) (hj : j ≤ N) : (j:ℝ)*(v 1-v 0) ≤ v j-v 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prior := ih (by omega)
      have next := slopes j (by omega)
      push_cast
      linarith
  exact sum N le_rfl

/-- A central excess of size D must cost N*D across N pairs of fibres.
    A uniform horizontal second difference 4*h² also costs 4*N²*h². -/
theorem central_cost (up dn : ℕ → ℝ) (h D : ℝ) (N : ℕ)
    (centre : up 0 = dn 0)
    (above : ∀ j : ℕ, j+2 ≤ N → 4*h^2 ≤ up j + up (j+2) - 2*up (j+1))
    (below : ∀ j : ℕ, j+2 ≤ N → 4*h^2 ≤ dn j + dn (j+2) - 2*dn (j+1))
    (crossing : 4*h^2 + D ≤ up 1+dn 1-2*up 0) :
    4*(N:ℝ)^2*h^2+(N:ℝ)*D ≤ up N+dn N-2*up 0 := by
  let resid (v : ℕ → ℝ) (j : ℕ) : ℝ := v j-2*h^2*(j:ℝ)^2
  have along (v : ℕ → ℝ) (step : ∀ j : ℕ, j+2 ≤ N →
      4*h^2 ≤ v j + v (j+2) - 2*v (j+1)) :
      (N:ℝ)*(v 1-v 0-2*h^2) ≤ v N-v 0-2*h^2*(N:ℝ)^2 := by
    have cv (j : ℕ) (hj : j+2 ≤ N) :
        0 ≤ resid v j+resid v (j+2)-2*resid v (j+1) := by
      dsimp [resid]
      push_cast
      nlinarith only [step j hj]
    have rr := ray (resid v) N cv
    simp [resid] at rr
    linarith only [rr]
  have plus := along up above
  have minus := along dn below
  rw [←centre] at minus
  have mid := mul_le_mul_of_nonneg_left crossing (show 0≤(N:ℝ) by positivity)
  nlinarith only [plus,minus,mid]

theorem oscillation_cost (up dn : ℕ → ℝ) (h D B : ℝ) (N : ℕ)
    (centre : up 0 = dn 0)
    (above : ∀ j : ℕ, j+2 ≤ N → 4*h^2 ≤ up j + up (j+2) - 2*up (j+1))
    (below : ∀ j : ℕ, j+2 ≤ N → 4*h^2 ≤ dn j + dn (j+2) - 2*dn (j+1))
    (crossing : 4*h^2 + D ≤ up 1+dn 1-2*up 0)
    (bu : up N-up 0 ≤ B) (bd : dn N-up 0 ≤ B) :
    4*(N:ℝ)^2*h^2+(N:ℝ)*D ≤ 2*B := by
  linarith only [central_cost up dn h D N centre above below crossing,bu,bd]

#print axioms central_cost
#print axioms oscillation_cost
end FibreShearGrid
