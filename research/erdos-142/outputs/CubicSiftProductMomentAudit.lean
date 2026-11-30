import CubicSiftTensorAudit
import CubicSiftMomentAudit
import CubicSiftSemigroupAudit

/-! Exponential moment and upper tail for actual independent endpoints on
a product of cyclic groups of orders at least eleven. All kernel identities
and analytic norm bounds are supplied by checked dependencies. -/

namespace CubicSiftProductMomentAudit
noncomputable section

open scoped BigOperators

abbrev Group {D : ℕ} (p : Fin D → ℕ) := (i : Fin D) → ZMod (p i)

variable {D : ℕ} (p : Fin D → ℕ) [∀ i, NeZero (p i)]

def score (x : Group p) : ℝ := ∑ i, CubicSiftRealKernelAudit.phi (x i)
def kernel (w : ℝ) (x : Group p) : ℝ := ∏ i, CubicSiftRealKernelAudit.kernel w (x i)

theorem mass_product : CubicSiftMomentAudit.mass (Group p) = ∏ i, (p i : ℝ)⁻¹ := by
  simp [CubicSiftMomentAudit.mass, Group, Fintype.card_pi]

private theorem four_modes {q : ℕ} [NeZero q] (x : ZMod q) :
    |CubicSiftRealKernelAudit.phi x| ≤ 4 := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  rw [CubicSiftRealKernelAudit.phi_int]
  apply abs_le.mpr
  constructor
  · linarith [Real.neg_one_le_cos (2*Real.pi*j/q), Real.neg_one_le_cos (4*Real.pi*j/q)]
  · linarith [Real.cos_le_one (2*Real.pi*j/q), Real.cos_le_one (4*Real.pi*j/q)]

private theorem site {q : ℕ} [NeZero q] (hq : 11 ≤ q)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    CubicSiftTensorAudit.Contracts (1+8*w^2) (fun _ : ZMod q => (q:ℝ)⁻¹)
      (fun x y => (q:ℝ)⁻¹ * CubicSiftRealKernelAudit.kernel w (x-y)) := by
  intro f hf
  have act : (CubicSiftTensorAudit.act
      (fun x y => (q:ℝ)⁻¹*CubicSiftRealKernelAudit.kernel w (x-y)) f) =
      CubicSiftRealKernelAudit.smooth w f := by
    funext x
    unfold CubicSiftTensorAudit.act CubicSiftRealKernelAudit.smooth CubicSiftRealKernelAudit.mean
    apply Finset.sum_congr rfl; intros; ring
  rw [act]
  exact CubicSiftRealKernelAudit.one_site hq f hf hw hw'

/-- The product's physical convolution obeys the tensorized Lp to L2 estimate. -/
theorem concrete_contraction (hp : ∀ i, 11 ≤ p i) (f : Group p → ℝ)
    (hf : ∀ x, 0 ≤ f x) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    CubicSiftMomentAudit.ltwo (CubicSiftMomentAudit.smooth (kernel p w) f) ≤
      CubicSiftMomentAudit.lp (1+8*w^2) f := by
  have tens := CubicSiftTensorAudit.finite_product_contracts D (fun i => ZMod (p i))
    (p := 1+8*w^2) (by positivity) (fun i _ => (p i : ℝ)⁻¹)
    (fun i x y => (p i : ℝ)⁻¹*CubicSiftRealKernelAudit.kernel w (x-y))
    (fun _ _ => by positivity)
    (fun i x y => mul_nonneg (by positivity)
      (CubicSiftRealKernelAudit.kernel_nonnegative hw hw' _))
    (fun i => site (hp i) hw hw') f hf
  have act : CubicSiftTensorAudit.act
       (fun x y : Group p => ∏ i, ((p i : ℝ)⁻¹*CubicSiftRealKernelAudit.kernel w (x i-y i))) f =
       CubicSiftMomentAudit.smooth (kernel p w) f := by
    funext x
    unfold CubicSiftTensorAudit.act CubicSiftMomentAudit.smooth kernel
    apply Finset.sum_congr rfl; intro y _
    dsimp only
    rw [Finset.prod_mul_distrib, ← mass_product p]
    change _ = _ * ∏ i, CubicSiftRealKernelAudit.kernel w (x i-y i)
    ring
  rw [act] at tens
  simpa only [CubicSiftTensorAudit.ltwo, CubicSiftTensorAudit.lp, ← mass_product,
    CubicSiftMomentAudit.ltwo, CubicSiftMomentAudit.lp] using tens

private theorem semigroup (hp : ∀ i, 11 ≤ p i) (w v : ℝ) (t : Group p) :
    (∏ i, (1+(w*v)*CubicSiftRealKernelAudit.phi (t i))) =
      ∑ z, CubicSiftMomentAudit.mass (Group p)*kernel p w (t-z)*kernel p v z := by
  have h := CubicSiftSemigroupAudit.product_kernel_semigroup p hp w v t 0
  simp only [Pi.zero_apply,sub_zero,zero_sub,CubicSiftSemigroupAudit.kernel_even] at h
  calc
    _ = ∏ i, CubicSiftRealKernelAudit.kernel (w*v) (t i) := rfl
    _ = _ := by
      rw [← h]
      apply Finset.sum_congr rfl; intro z _
      simp only [Finset.prod_mul_distrib, ← mass_product, kernel, Pi.sub_apply]
      ring

/-- Independent normalized densities on the whole product; they need not factor. -/
theorem concrete_moment (hp : ∀ i, 11 ≤ p i) (f g : Group p → ℝ)
    {w v k l : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/4)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (onef : ∑ x, CubicSiftMomentAudit.mass (Group p)*f x = 1)
    (oneg : ∑ x, CubicSiftMomentAudit.mass (Group p)*g x = 1)
    (capf : ∀ x, f x ≤ Real.exp k) (capg : ∀ x, g x ≤ Real.exp l) :
    CubicSiftMomentAudit.lawPair f g (fun t => Real.exp ((w*v)*score p t)) ≤
      Real.exp (16*(D:ℝ)*(w*v)^2 + 8*w^2*k + 8*v^2*l) := by
  apply CubicSiftMomentAudit.product_moment
    (fun i (x : Group p) => CubicSiftRealKernelAudit.phi (x i)) f g
    hw hw' hv hv' hk hl hf hg onef oneg capf capg (fun i x => four_modes (x i))
    (kernel p w) (kernel p v) _ (semigroup p hp w v)
    (concrete_contraction p hp f hf hw hw') (concrete_contraction p hp g hg hv hv')
  intro z
  simp only [kernel, Pi.neg_apply, CubicSiftSemigroupAudit.kernel_even]

section UniformEndpoints

variable {G : Type*} [Fintype G] [Nonempty G]
open scoped Classical

def density (S : Finset G) (x : G) : ℝ := if x ∈ S then (Fintype.card G : ℝ)/S.card else 0
def cost (S : Finset G) : ℝ := Real.log ((Fintype.card G : ℝ)/S.card)

theorem endpoint_density_facts (S : Finset G) (hS : S.Nonempty) :
    (0 ≤ cost S) ∧ (∀ x, 0 ≤ density S x) ∧
    (∑ x, CubicSiftMomentAudit.mass G * density S x = 1) ∧
    (∀ x, density S x ≤ Real.exp (cost S)) := by
  classical
  have n : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have s : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have le : (S.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ S
  refine ⟨Real.log_nonneg ((one_le_div s).mpr le), ?_, ?_, ?_⟩
  · intro x; unfold density; split_ifs <;> positivity
  · simp [CubicSiftMomentAudit.mass, density, mul_ite, Finset.sum_ite_mem]
    field_simp
  · intro x
    rw [cost, Real.exp_log (div_pos n s)]
    by_cases hx : x ∈ S
    · simp [density,hx]
    · simpa [density,hx] using (div_nonneg n.le s.le)

/-- For arbitrary nonempty endpoint subsets the costs are exactly log(|G|/|S|). -/
theorem set_moment (hp : ∀ i, 11 ≤ p i) (A B : Finset (Group p))
    (hA : A.Nonempty) (hB : B.Nonempty) {w v : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    CubicSiftMomentAudit.lawPair (density A) (density B)
      (fun t => Real.exp ((w*v)*score p t)) ≤
      Real.exp (16*(D:ℝ)*(w*v)^2 + 8*w^2*cost A + 8*v^2*cost B) := by
  rcases endpoint_density_facts A hA with ⟨ca,ha,ma,ba⟩
  rcases endpoint_density_facts B hB with ⟨cb,hb,mb,bb⟩
  exact concrete_moment p hp _ _ hw hw' hv hv' ca cb ha hb ma mb ba bb

theorem set_tail (hp : ∀ i, 11 ≤ p i) (A B : Finset (Group p))
    (hA : A.Nonempty) (hB : B.Nonempty) {w v : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/4) (h : ℝ) :
    CubicSiftMomentAudit.lawPair (density A) (density B)
      (fun t => if h ≤ score p t then 1 else 0) ≤
      Real.exp (-(w*v)*h + (16*(D:ℝ)*(w*v)^2 + 8*w^2*cost A + 8*v^2*cost B)) := by
  exact CubicSiftMomentAudit.independent_tail _ _ _ (mul_nonneg hw hv)
    (endpoint_density_facts A hA).2.1 (endpoint_density_facts B hB).2.1 (set_moment p hp A B hA hB hw hw' hv hv')

end UniformEndpoints
end
end CubicSiftProductMomentAudit

#print axioms CubicSiftProductMomentAudit.mass_product
#print axioms CubicSiftProductMomentAudit.concrete_contraction
#print axioms CubicSiftProductMomentAudit.concrete_moment
#print axioms CubicSiftProductMomentAudit.set_moment
#print axioms CubicSiftProductMomentAudit.set_tail
