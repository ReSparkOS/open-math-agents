import CubicSiftBoundedDifferencesAudit
import CubicSiftSamplingMeanAudit
import CubicSiftSamplingStabilityAudit
import CubicSiftSimultaneousAudit

namespace CubicSiftUniformRoundingAudit
open scoped BigOperators
open CubicSiftSamplingMeanAudit

private theorem mgf_general {G : Type*} [Fintype G] (θ c : G → ℝ)
    (F : (G → Bool) → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hc : ∀ i, 0 ≤ c i)
    (hF : CubicSiftBoundedDifferencesAudit.BoundedDifferences F c) (s : ℝ) :
    expect θ (fun x => Real.exp (s*(F x - expect θ F))) ≤ Real.exp (s^2/2*∑ i, (c i)^2) := by
  classical
  let e := (Fintype.equivFin G).symm
  let b := e.arrowCongr (Equiv.refl Bool)
  have eval (x : Fin (Fintype.card G) → Bool) (i : G) : b x i = x (e.symm i) := rfl
  have mass_eq (x : Fin (Fintype.card G) → Bool) :
      CubicSiftBoundedDifferencesAudit.weight (fun j => θ (e j)) x = weight θ (b x) := by
    unfold CubicSiftBoundedDifferencesAudit.weight weight
    rw [← Equiv.prod_comp e (fun i => if b x i then θ i else 1 - θ i)]
    simp only [eval,Equiv.symm_apply_apply,CubicSiftBoundedDifferencesAudit.bitWeight]
  have move (H : (G → Bool) → ℝ) :
      CubicSiftBoundedDifferencesAudit.expect (fun j => θ (e j)) (fun x => H (b x)) = expect θ H := by
    unfold CubicSiftBoundedDifferencesAudit.expect expect
    simp_rw [mass_eq]
    exact Equiv.sum_comp b (fun x => weight θ x * H x)
  have hf : CubicSiftBoundedDifferencesAudit.BoundedDifferences
      (fun x => F (b x)) (fun j => c (e j)) := by
    intro i x y hxy
    apply hF
    intro j hj
    simp only [eval]
    exact hxy _ (fun he => hj (by simpa using congrArg e he))
  have result := CubicSiftBoundedDifferencesAudit.mgf_bound
    (fun j => θ (e j)) (fun j => c (e j)) (fun x => F (b x))
    (fun i => hθ _) (fun i => hc _) hf s
  rw [move F, Equiv.sum_comp e (fun i => (c i)^2)] at result
  exact (move (fun x => Real.exp (s*(F x - expect θ F)))) ▸ result

variable {G : Type*} [Fintype G] [AddCommGroup G]

private noncomputable def obs : G ⊕ Bool → (G → Bool) → ℝ
  | .inl t => diffCount t
  | .inr false => density
  | .inr true => apCount

private theorem sensitivity (j : G ⊕ Bool) :
    CubicSiftBoundedDifferencesAudit.BoundedDifferences (obs j)
      (fun _ => 3/(Fintype.card G:ℝ)) := by
  intro i x y xy
  have hb (w : G → Bool) (z : G) : 0 ≤ bit w z ∧ bit w z ≤ 1 := by
    unfold bit; split <;> norm_num
  have h := CubicSiftSamplingStabilityAudit.single_change (bit x) (bit y) (hb _) (hb _) i
    (fun z hz => by simp only [bit,xy z hz])
  dsimp only at h
  have hQ : (0:ℝ) ≤ Fintype.card G := by positivity
  cases j with
  | inl t => exact (h.2.1 t).trans (div_le_div_of_nonneg_right (by norm_num) hQ)
  | inr b =>
    cases b
    · exact h.1.trans (div_le_div_of_nonneg_right (by norm_num) hQ)
    · exact h.2.2

/-- One actual mask realizes every difference count simultaneously with the
specified density and ordered progression count, under non-identical Bernoulli
site probabilities. Expectations use the explicit finite product measure. -/
theorem rounding (θ : G → ℝ) (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) {t : ℝ} (ht : 0 < t)
    (budget : 2*((Fintype.card G:ℝ)+2) < Real.exp ((Fintype.card G:ℝ)*t^2/18)) :
    ∃ ω : G → Bool, |density ω - expect θ density| < t ∧
      (∀ d, |diffCount d ω - expect θ (diffCount d)| < t) ∧
      |apCount ω - expect θ apCount| < t := by
  classical
  let Q : ℝ := Fintype.card G
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let c := fun _ : G => (3/Q)
  let lam := t*Q/9
  have bnd (s : ℝ) (i : G ⊕ Bool) :
      expect θ (fun x => Real.exp (s*(obs i x - expect θ (obs i)))) ≤
      Real.exp (s^2/2*(9/Q)) := by
    have h := mgf_general θ c (obs i) hθ (fun _ => by dsimp [c]; positivity) (sensitivity i) s
    have sumsq : ∑ j, c j ^ 2 = 9/Q := by
      simp [c]; change Q * (3/Q)^2 = 9/Q; field_simp; ring
    rwa [sumsq] at h
  have mass : ∑ x, weight θ x = 1 := by simpa [expect] using total_mass θ
  obtain ⟨ω,_,hw⟩ := CubicSiftSimultaneousAudit.select_good (weight θ)
    (fun (i : G ⊕ Bool) x => obs i x - expect θ (obs i))
    (lam := lam) (t := t) (by dsimp [lam]; positivity) mass
    (weight_nonneg θ (fun x => (hθ x).1) (fun x => (hθ x).2))
    (fun i => bnd lam i)
    (fun i => by simpa only [neg_sq,expect] using bnd (-lam) i)
    (by
      simpa only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat] using
        CubicSiftSimultaneousAudit.uniform_budget hQ budget)
  exact ⟨ω,hw (.inr false),fun d => hw (.inl d),hw (.inr true)⟩

#print axioms rounding
end CubicSiftUniformRoundingAudit
