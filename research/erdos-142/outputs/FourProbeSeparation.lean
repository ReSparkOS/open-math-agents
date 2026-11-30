import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Four modular probes detect a nonzero residue at scale 1/(2M). -/
namespace FourProbeSeparation

private theorem unwrap {p M a b : ℤ} (hM : 1 ≤ M)
    (cong : M*a ≡ b [ZMOD p]) (ha : 2*M*|a| < p) (hb : 2*M*|b| < p) :
    b = M*a := by
  have hl : |b| ≤ M*|b| := le_mul_of_one_le_left (abs_nonneg _) hM
  have hh : |b-M*a| < p := by
    apply lt_of_le_of_lt (abs_sub b (M*a))
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ M)]
    linarith
  have hdiv : p ∣ |b-M*a| := (dvd_abs _ _).mpr cong.dvd
  exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hh hdiv))

/-- The integer statement holds with the slightly weaker size assumption p ≤ 2M^4.
The smallness condition on all four integer representatives entails centering. -/
theorem four_small_implies_zero {p M a₀ a₁ a₂ a₃ : ℤ} (hM : 1 ≤ M)
    (capacity : p ≤ 2*M^4)
    (c₁ : M*a₀ ≡ a₁ [ZMOD p]) (c₂ : M*a₁ ≡ a₂ [ZMOD p]) (c₃ : M*a₂ ≡ a₃ [ZMOD p])
    (s₀ : 2*M*|a₀| < p) (s₁ : 2*M*|a₁| < p) (s₂ : 2*M*|a₂| < p)
    (s₃ : 2*M*|a₃| < p) : a₀ = 0 := by
  have r₁ := unwrap hM c₁ s₀ s₁
  have r₂ := unwrap hM c₂ s₁ s₂
  have r₃ := unwrap hM c₃ s₂ s₃
  rw [r₃,r₂,r₁] at s₃
  simp only [abs_mul,abs_of_nonneg (by omega : 0 ≤ M)] at s₃
  by_contra h
  have hbase : 1 ≤ |a₀| := by have := abs_pos.mpr h; omega
  have hl := le_mul_of_one_le_right (show 0 ≤ 2*M^4 by positivity) hbase
  nlinarith

/-- Explicitly on residues: for any integer lifts of z, Mz, M²z and M³z, one
lifts a nonzero z to absolute size at least p/(2M). Primality is unnecessary. -/
theorem residue_separation {p M : ℕ} (hM : 1 ≤ M) (capacity : p ≤ 2*M^4)
    (z : ZMod p) (hz : z ≠ 0) (a : Fin 4 → ℤ)
    (lifts : ∀ i, (a i : ZMod p) = (M : ZMod p)^i.val*z) :
    ∃ i, (p : ℤ) ≤ 2*(M : ℤ)*|a i| := by
  by_contra! small
  have step (i j : Fin 4) (hj : j.val = i.val+1) : (M:ℤ)*a i ≡ a j [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [Int.cast_mul,Int.cast_natCast,lifts i,lifts j,hj,pow_succ]
    ring
  have hzero := four_small_implies_zero (M:=(M:ℤ)) (p:=(p:ℤ))
    (by exact_mod_cast hM) (by exact_mod_cast capacity)
    (step 0 1 rfl) (step 1 2 rfl) (step 2 3 rfl) (small 0) (small 1) (small 2) (small 3)
  have hz' := lifts 0
  rw [hzero] at hz'
  exact hz (by simpa using hz'.symm)

#print axioms four_small_implies_zero
#print axioms residue_separation

end FourProbeSeparation
