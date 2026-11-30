import CubicSiftProductMomentAudit
import CubicSiftTailAudit

/-! Concrete quartic lower bound for successful sifting endpoints. The
height of the actual off-zero correlation level is the profile input. -/

namespace CubicSiftEndpointCostAudit

open scoped BigOperators Classical
open CubicSiftProductMomentAudit

noncomputable section

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Logarithm of twice the inverse relative density. -/
def endpointCost (A : Finset G) := Real.log 2 + cost A

theorem endpointCost_eq (A : Finset G) (hA : A.Nonempty) :
    endpointCost A = Real.log (2*((Fintype.card G : ℝ)/A.card)) := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp [endpointCost,cost,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (div_pos hn ha).ne']

/-- Ordinary probability of a single point for a uniform draw from A. -/
def weight (A : Finset G) (x : G) := CubicSiftMomentAudit.mass G * density A x

theorem uniform_point (A : Finset G) (x : G) :
    weight A x = if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  by_cases hx : x ∈ A <;> simp [weight, density, CubicSiftMomentAudit.mass, hx, div_eq_mul_inv, hn]

private theorem prob_data (A : Finset G) (hA : A.Nonempty) :
    Real.log 2 ≤ endpointCost A ∧ (∀ x, 0 ≤ weight A x) ∧
    (∑ x, weight A x = 1) ∧ (∀ x, weight A x ≤ Real.exp (endpointCost A)/Fintype.card G) := by
  rcases endpoint_density_facts A hA with ⟨hn,hd,hm,hc⟩
  have hu : 0 ≤ CubicSiftMomentAudit.mass G := by unfold CubicSiftMomentAudit.mass; positivity
  refine ⟨by dsimp [endpointCost]; linarith, fun x => mul_nonneg hu (hd x), hm, ?_⟩
  intro x
  have cmp : cost A ≤ endpointCost A := by
    dsimp [endpointCost]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  calc
    _ ≤ CubicSiftMomentAudit.mass G * Real.exp (endpointCost A) :=
      mul_le_mul_of_nonneg_left ((hc x).trans (Real.exp_le_exp.mpr cmp)) hu
    _ = _ := by simp [CubicSiftMomentAudit.mass, div_eq_mul_inv, mul_comm]

/-- Probability of any selected difference, for independent draws from A and B. -/
def success (A B S : Finset G) :=
  ∑ z : G × G, if z.1-z.2 ∈ S then weight A z.1 * weight B z.2 else 0

theorem success_count (A B S : Finset G) :
    success A B S =
      (((A ×ˢ B).filter (fun z => z.1-z.2 ∈ S)).card : ℝ) / ((A.card : ℝ)*B.card) := by
  classical
  let E := (A ×ˢ B).filter (fun z => z.1-z.2 ∈ S)
  have point (z : G × G) :
      (if z.1-z.2 ∈ S then weight A z.1*weight B z.2 else 0) =
      (if z ∈ E then (A.card : ℝ)⁻¹*(B.card : ℝ)⁻¹ else 0) := by
    by_cases ha : z.1 ∈ A <;> by_cases hb : z.2 ∈ B <;> by_cases hs : z.1-z.2 ∈ S <;>
      simp [E,uniform_point,ha,hb,hs]
  calc
    _ = ∑ z : G × G, (if z ∈ E then (A.card : ℝ)⁻¹*(B.card : ℝ)⁻¹ else 0) :=
      Finset.sum_congr rfl (fun z _ => point z)
    _ = _ := by
      change _ = (E.card : ℝ) / ((A.card : ℝ)*B.card)
      simp [Finset.sum_ite_mem, div_eq_mul_inv, mul_comm]

/-- Independently uniform endpoints have diagonal probability bounded by their
smaller point-probability upper bound, including for very unequal end sets. -/
theorem diagonal_bound (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (∑ z : G × G, if z.1 = z.2 then weight A z.1 * weight B z.2 else 0) ≤
      Real.exp (min (endpointCost A) (endpointCost B)) / Fintype.card G := by
  classical
  rcases prob_data A hA with ⟨_,na,ma,pa⟩
  rcases prob_data B hB with ⟨_,nb,mb,pb⟩
  simp only [Fintype.sum_prod_type,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rcases le_total (endpointCost A) (endpointCost B) with h | h
  · rw [min_eq_left h]
    calc
      _ ≤ ∑ x, (Real.exp (endpointCost A)/Fintype.card G) * weight B x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (pa x) (nb x)
      _ = _ := by rw [← Finset.mul_sum,mb,mul_one]
  · rw [min_eq_right h]
    calc
      _ ≤ ∑ x, weight A x * (Real.exp (endpointCost B)/Fintype.card G) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pb x) (na x)
      _ = _ := by rw [← Finset.sum_mul,ma,one_mul]

private theorem cube_size (m : ℕ) (p : Fin (m^3) → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 11 ≤ p i) :
    Real.exp ((m:ℝ)^3) ≤ (Fintype.card (Group p) : ℝ) := by
  apply CubicSiftTailAudit.crt_size
  have h : 11^(m^3) ≤ Fintype.card (Group p) := by
    have step := Finset.prod_le_prod' (s := Finset.univ)
      (f := fun _ : Fin (m^3) => 11) (g := p) (fun i _ => hp i)
    simpa [CubicSiftProductMomentAudit.Group,Fintype.card_pi] using step
  exact_mod_cast h

/-- Nonempty arbitrary sets in the actual cyclic product. The two remaining
model-specific assumptions are the off-diagonal score implication and success
of the rectangle. The group size, diagonal, and exponential moment are proved. -/
theorem successful_endpoint_cost (m : ℕ) (hm : 2^30 ≤ m) (p : Fin (m^3) → ℕ)
    [∀ i, NeZero (p i)] (hp : ∀ i, 11 ≤ p i) (A B S : Finset (Group p))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (profile : ∀ z ∈ S, z ≠ 0 → (1/512:ℝ)*(m:ℝ)^2 ≤ score p z)
    (hsuccess : 1-1/2^12 ≤ success A B S) :
    (1/2^40:ℝ)*(m:ℝ)^4 < endpointCost A * endpointCost B := by
  classical
  let H := Group p
  let prob (z : H × H) := weight A z.1 * weight B z.2
  let good (z : H × H) := decide (z.1-z.2 ∈ S ∧ z.1 ≠ z.2)
  rcases prob_data A hA with ⟨ka,na,_,_⟩
  rcases prob_data B hB with ⟨kb,nb,_,_⟩
  have pos (z : H × H) : 0 ≤ prob z := mul_nonneg (na _) (nb _)
  have hd : success A B S ≤
      (∑ z, if good z then prob z else 0) +
      Real.exp (min (endpointCost A) (endpointCost B)) / Fintype.card H := by
    calc
      _ ≤ (∑ z, if good z then prob z else 0) +
          (∑ z : H × H, if z.1 = z.2 then prob z else 0) := by
        rw [← Finset.sum_add_distrib]
        unfold success
        apply Finset.sum_le_sum; intro z _
        by_cases h₀ : z.1=z.2
        · by_cases h₁ : (0:H) ∈ S <;> simp [good,h₀,h₁,prob,mul_nonneg (na _) (nb _)]
        · by_cases h₁ : z.1-z.2 ∈ S <;> simp [good,h₀,h₁,prob]
      _ ≤ _ := by
        apply add_le_add le_rfl
        convert! diagonal_bound A B hA hB using 1
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z.1=z.2 <;> simp [hz,prob]
  have mg (w v : ℝ) (hw : 0 < w) (hw' : w ≤ 1/4) (hv : 0 < v) (hv' : v ≤ 1/4) :
      (∑ z : H × H, prob z * Real.exp ((w*v)*score p (z.1-z.2))) ≤
      Real.exp (16*(m:ℝ)^3*(w*v)^2 + 8*w^2*endpointCost A + 8*v^2*endpointCost B) := by
    rw [Fintype.sum_prod_type]
    have base := set_moment p hp A B hA hB hw.le hw' hv.le hv'
    simp only [Nat.cast_pow] at base
    apply base.trans (Real.exp_le_exp.mpr ?_)
    unfold endpointCost
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_nonneg (sq_nonneg w) hlog, mul_nonneg (sq_nonneg v) hlog]
  have result := CubicSiftTailAudit.mgf_implies_quartic prob
    (fun z : H × H => score p (z.1-z.2)) good m (endpointCost A) (endpointCost B)
    (Fintype.card H) (success A B S) (by exact_mod_cast hm) ka kb (cube_size m p hp)
    pos (fun z hz => by
      have he : z.1-z.2 ∈ S ∧ z.1 ≠ z.2 := of_decide_eq_true hz
      exact profile _ he.1 (sub_ne_zero.mpr he.2)) hd hsuccess mg
  norm_num [CubicSiftTailAudit.δ, CubicSiftTailAudit.a] at result ⊢
  exact result

end
end CubicSiftEndpointCostAudit

#print axioms CubicSiftEndpointCostAudit.endpointCost_eq
#print axioms CubicSiftEndpointCostAudit.success_count
#print axioms CubicSiftEndpointCostAudit.diagonal_bound
#print axioms CubicSiftEndpointCostAudit.successful_endpoint_cost
