import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Audit of the Case A Light-Overlap Mechanism (`Lemma C`, Board 0366)

This module formalizes in Lean 4.33.1 + Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`)
all five algebraic, combinatorial, and analytic pillars of Case A (`0366-gemini.md`):

1. `caseA_reassociation_and_truncation`:
   Exact convolution re-association `(ν * F)(0) = ⟨μA, ν * (f1 * μ2)⟩` on any finite abelian
   group `G`, together with the pointwise truncation lower bound
   `⟨μA, ν * (h * μ2)⟩ ≤ (ν * F)(0)` whenever `h ≤ f1` and `μA, μ2, ν ≥ 0`.
2. `bohr_volume_cancellation_holder`:
   Exact discrete Hölder + Bohr-volume cancellation (`μ(B₁)^{\mp 1/p}` cancels identically):
   for `μ_{A'} = (|G|/|A'|) 1_{A'}`, `0 ≤ h ≤ C_M * (|G| / |B₁|)` with `𝔼_G h ≤ 1`,
   and `‖g̃ - g‖_{L^p(G)} ≤ δ * ‖h‖_{L^p(G)}` (`p ≥ 1`),
   `|⟨μ_{A'}, g̃ - g⟩| ≤ δ * (|B₁| / |A'|)^(1/p) * C_M^(1 - 1/p) * (|G| / |B₁|)`.
3. `croot_sisask_bohr_pigeonhole`:
   Exact localized pigeonhole step on `(A₂ + B₇)^m`: if `|A₂ + B₇| ≤ K * |A₂|` and
   `2 * |𝒢| ≥ |A₂|^m` (`𝒢 ⊆ A₂^m`), there exists a center `w ∈ (A₂ + B₇)^m` whose fiber
   `X₀ = {x ∈ B₇ : (w_i - x)_i ∈ 𝒢} ⊆ B₇` is nonempty and satisfies `2 * K^m * |X₀| ≥ |B₇|`.
4. `almost_period_diff_bound`:
   Exact translation-invariant `L^p(G)` Minkowski triangle inequality showing that for any
   `x₁, x₂ ∈ X₀`, shifting `g` by `x₂ - x₁` changes `g` in `L^p(G)` by at most `2 * ε₀` (`p ≥ 1`).
5. `rademacher_even_khintchine`:
   Exact Gaussian-constant Khintchine inequality for all even integer moments `p = 2r`:
   `𝔼_{ε ∈ {±1}^m} (∑ ± c_i)^(2r) ≤ (2r - 1)!! * (∑ c_i^2)^r ≤ (2r)^r * (∑ c_i^2)^r`.
-/

open scoped BigOperators Pointwise

namespace Erdos142.U1CaseA

section Convolutions

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Normalized Haar expectation `𝔼_{x ∈ G} f(x)` on a finite abelian group `G`. -/
noncomputable def haarExpect (f : G → ℝ) : ℝ :=
  (∑ x : G, f x) / (Fintype.card G : ℝ)

/-- Normalized inner product `⟨f, g⟩ = 𝔼_{x ∈ G} f(x) g(x)`. -/
noncomputable def haarInner (f g : G → ℝ) : ℝ :=
  haarExpect (fun x => f x * g x)

/-- Normalized convolution `(f * g)(x) = 𝔼_{y ∈ G} f(y) g(x - y)`. -/
noncomputable def haarConv (f g : G → ℝ) (x : G) : ℝ :=
  haarExpect (fun y => f y * g (x - y))

/-- Normalized difference convolution `(f ∘ g)(x) = 𝔼_{y ∈ G} f(y) g(x + y)`. -/
noncomputable def haarDiffConv (f g : G → ℝ) (x : G) : ℝ :=
  haarExpect (fun y => f y * g (x + y))

/-- Reflection `f⁻(x) = f(-x)`. -/
def reflectFn (f : G → ℝ) (x : G) : ℝ := f (-x)

lemma haarDiffConv_eq_haarConv_reflect (f g : G → ℝ) (x : G) :
    haarDiffConv f g x = haarConv (reflectFn f) g x := by
  unfold haarDiffConv haarConv haarExpect reflectFn
  congr 1
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y => ?_
  simp [sub_eq_add_neg]

lemma haarConv_comm (f g : G → ℝ) (x : G) :
    haarConv f g x = haarConv g f x := by
  unfold haarConv haarExpect
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp [mul_comm]

lemma haarConv_comm_fn (f g : G → ℝ) : haarConv f g = haarConv g f :=
  funext (haarConv_comm f g)

lemma haarConv_assoc (f g k : G → ℝ) (x : G) :
    haarConv (haarConv f g) k x = haarConv f (haarConv g k) x := by
  unfold haarConv haarExpect
  have h1 : (∑ y : G, (∑ u : G, f u * g (y - u)) / (Fintype.card G : ℝ) * k (x - y)) /
      (Fintype.card G : ℝ) =
      (∑ y : G, ∑ u : G, f u * g (y - u) * k (x - y)) /
        ((Fintype.card G : ℝ) * (Fintype.card G : ℝ)) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, div_div]
  have h2 : (∑ u : G, f u * ((∑ v : G, g v * k (x - u - v)) / (Fintype.card G : ℝ))) /
      (Fintype.card G : ℝ) =
      (∑ u : G, ∑ v : G, f u * (g v * k (x - u - v))) /
        ((Fintype.card G : ℝ) * (Fintype.card G : ℝ)) := by
    simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum, div_div]
  rw [h1, h2]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun v => ?_
  have hsub : x - u - (v - u) = x - v := by abel
  simp only [Equiv.subRight_apply]
  rw [← hsub, mul_assoc]

lemma haarConv_assoc_fn (f g k : G → ℝ) :
    haarConv (haarConv f g) k = haarConv f (haarConv g k) :=
  funext (haarConv_assoc f g k)

lemma haarConv_reflect_zero (f M : G → ℝ) :
    haarConv (reflectFn f) M 0 = haarInner f M := by
  unfold haarConv haarInner haarExpect reflectFn
  congr 1
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y => ?_
  simp

lemma haarConv_mono_left {f₁ f₂ g : G → ℝ}
    (hf : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    haarConv f₁ g x ≤ haarConv f₂ g x := by
  unfold haarConv haarExpect
  gcongr with y _
  exact mul_le_mul_of_nonneg_right (hf y) (hg (x - y))

lemma haarConv_mono_right {f g₁ g₂ : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g₁ x ≤ g₂ x) (x : G) :
    haarConv f g₁ x ≤ haarConv f g₂ x := by
  rw [haarConv_comm f g₁, haarConv_comm f g₂]
  exact haarConv_mono_left hg hf x

/-- **Pillar 1 (`caseA_reassociation_and_truncation`):**
For `F = (μA ∘ μA) * (μ1 ∘ μ2)` and `f1 = μA * μ1⁻`, any measure `ν ≥ 0` satisfies
`(ν * F)(0) = ⟨μA, ν * (f1 * μ2)⟩`, and any pointwise lower truncation `h ≤ f1` yields
`⟨μA, ν * (h * μ2)⟩ ≤ (ν * F)(0)`. -/
theorem caseA_reassociation_and_truncation
    (μA μ1 μ2 ν h : G → ℝ)
    (hμA : ∀ x, 0 ≤ μA x) (hμ2 : ∀ x, 0 ≤ μ2 x) (hν_nonneg : ∀ x, 0 ≤ ν x)
    (hh_le : ∀ x, h x ≤ haarConv μA (reflectFn μ1) x) :
    let F := haarConv (haarDiffConv μA μA) (haarDiffConv μ1 μ2)
    let f1 := haarConv μA (reflectFn μ1)
    haarConv ν F 0 = haarInner μA (haarConv ν (haarConv f1 μ2)) ∧
      haarInner μA (haarConv ν (haarConv h μ2)) ≤ haarConv ν F 0 := by
  intro F f1
  have hd1 : haarDiffConv μA μA = haarConv (reflectFn μA) μA :=
    funext (haarDiffConv_eq_haarConv_reflect μA μA)
  have hd2 : haarDiffConv μ1 μ2 = haarConv (reflectFn μ1) μ2 :=
    funext (haarDiffConv_eq_haarConv_reflect μ1 μ2)
  have hF_eq : F = haarConv (reflectFn μA) (haarConv f1 μ2) := by
    change haarConv (haarDiffConv μA μA) (haarDiffConv μ1 μ2) = _
    rw [hd1, hd2, haarConv_assoc_fn, ← haarConv_assoc_fn μA (reflectFn μ1) μ2]
  have hreassoc : haarConv ν F 0 = haarInner μA (haarConv ν (haarConv f1 μ2)) := by
    have hstep : haarConv ν F = haarConv (reflectFn μA) (haarConv ν (haarConv f1 μ2)) := by
      rw [hF_eq, ← haarConv_assoc_fn, haarConv_comm_fn ν (reflectFn μA), haarConv_assoc_fn]
    rw [congr_fun hstep 0, haarConv_reflect_zero]
  refine ⟨hreassoc, ?_⟩
  rw [hreassoc]
  unfold haarInner haarExpect
  gcongr with x _
  refine mul_le_mul_of_nonneg_left ?_ (hμA x)
  exact haarConv_mono_right hν_nonneg (fun y => haarConv_mono_left hh_le hμ2 y) x

end Convolutions

section BohrVolumeCancellation

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Normalized `L^p(G)` functional `(𝔼_{x ∈ G} |f(x)|^p)^(1/p)`. -/
noncomputable def haarLpNorm (p : ℝ) (f : G → ℝ) : ℝ :=
  ((∑ x : G, |f x| ^ p) / (Fintype.card G : ℝ)) ^ p⁻¹

/-- Normalized set indicator `μ_S(x) = (|G| / |S|) * 1_S(x)` in Raghavan's convention. -/
noncomputable def normIndicator (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then (Fintype.card G : ℝ) / (S.card : ℝ) else 0

omit [DecidableEq G] in
lemma haarInner_normIndicator [DecidableEq G] [Nonempty G] (S : Finset G) (f : G → ℝ) :
    (∑ x : G, normIndicator S x * f x) / (Fintype.card G : ℝ) =
      (∑ x ∈ S, f x) / (S.card : ℝ) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold normIndicator
  simp_rw [ite_mul, zero_mul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  calc
    (Fintype.card G : ℝ) / (S.card : ℝ) * (∑ x ∈ S, f x) / (Fintype.card G : ℝ)
        = ((Fintype.card G : ℝ) / (Fintype.card G : ℝ)) * ((∑ x ∈ S, f x) / (S.card : ℝ)) := by
      ring
    _ = (∑ x ∈ S, f x) / (S.card : ℝ) := by rw [div_self hG, one_mul]

/-- **Pillar 2 (`bohr_volume_cancellation_holder`):**
Exact discrete Hölder and Bohr-volume cancellation (`μ(B₁)^{\mp 1/p}` cancels identically).
For `μ_{A'} = (|G|/|A'|) 1_{A'}`, `0 ≤ h ≤ C_M * (|G|/|B₁|)` with `𝔼_G h ≤ 1`, and
`‖g̃ - g‖_{L^p(G)} ≤ δ * ‖h‖_{L^p(G)}` (`p ≥ 1`), the deviation `|⟨μ_{A'}, g̃ - g⟩|` is at most
`δ * (|B₁| / |A'|)^(1/p) * C_M^(1 - 1/p) * (|G| / |B₁|)`. -/
theorem bohr_volume_cancellation_holder
    [Nonempty G]
    (A' B₁ : Finset G) (hA'_ne : A'.Nonempty) (hB₁_ne : B₁.Nonempty)
    (p δ C_M : ℝ) (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hCM : 0 ≤ C_M)
    (h g g_tilde : G → ℝ)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_sum : (∑ x : G, h x) / (Fintype.card G : ℝ) ≤ 1)
    (hh_top : ∀ x, h x ≤ C_M * ((Fintype.card G : ℝ) / (B₁.card : ℝ)))
    (h_approx : haarLpNorm p (fun x => g_tilde x - g x) ≤ δ * haarLpNorm p h) :
    |(∑ x : G, normIndicator A' x * (g_tilde x - g x)) / (Fintype.card G : ℝ)| ≤
      δ * ((B₁.card : ℝ) / (A'.card : ℝ)) ^ p⁻¹ * C_M ^ (1 - p⁻¹) *
        ((Fintype.card G : ℝ) / (B₁.card : ℝ)) := by
  rw [haarInner_normIndicator A' (fun x => g_tilde x - g x)]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_inv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  have h1_sub_nonneg : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
  have hB_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr hB₁_ne.card_pos
  set M : ℝ := C_M * ((Fintype.card G : ℝ) / (B₁.card : ℝ))
  have hM_nonneg : 0 ≤ M := by positivity

  let d : G → ℝ := fun x => g_tilde x - g x
  let w : G → ℝ := fun x => if x ∈ A' then 1 else 0
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => by simp [w]; split_ifs <;> norm_num
  have hw_sum : ∑ x : G, w x = (A'.card : ℝ) := by simp [w]
  have h_holder := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp w (fun x => |d x|)
    hw_nonneg (fun _ => abs_nonneg _)
  have h_sum_d : ∑ x ∈ A', |d x| ≤ (A'.card : ℝ) ^ (1 - p⁻¹) * (∑ x : G, |d x| ^ p) ^ p⁻¹ := by
    have lhs_eq : ∑ x : G, w x * |d x| = ∑ x ∈ A', |d x| := by simp [w]
    rw [lhs_eq, hw_sum] at h_holder
    refine h_holder.trans ?_
    gcongr with x _
    have hwx : w x ≤ 1 := by simp [w]; split_ifs <;> norm_num
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hwx

  have h_lp_d : (∑ x : G, |d x| ^ p) ^ p⁻¹ = (Fintype.card G : ℝ) ^ p⁻¹ * haarLpNorm p d := by
    unfold haarLpNorm
    rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hG_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hG_pos _).ne']

  have h_lp_h : haarLpNorm p h ≤ M ^ (1 - p⁻¹) := by
    unfold haarLpNorm
    have h_pt : ∀ x : G, |h x| ^ p ≤ M ^ (p - 1) * h x := by
      intro x
      rw [abs_of_nonneg (hh_nonneg x)]
      by_cases hx : h x = 0
      · simp [hx, Real.zero_rpow hp_pos.ne']
      · have hx_pos : 0 < h x := lt_of_le_of_ne (hh_nonneg x) (Ne.symm hx)
        have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp
        calc
          h x ^ p = h x ^ (p - 1 + 1) := by ring_nf
          _ = h x ^ (p - 1) * h x := by rw [Real.rpow_add hx_pos, Real.rpow_one]
          _ ≤ M ^ (p - 1) * h x :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx_pos.le (hh_top x) hp_sub) hx_pos.le
    have h_avg : (∑ x : G, |h x| ^ p) / (Fintype.card G : ℝ) ≤ M ^ (p - 1) := by
      have hMp_nonneg : 0 ≤ M ^ (p - 1) := Real.rpow_nonneg hM_nonneg _
      calc
        (∑ x : G, |h x| ^ p) / (Fintype.card G : ℝ)
            ≤ (∑ x : G, M ^ (p - 1) * h x) / (Fintype.card G : ℝ) := by
          gcongr with x _
          exact h_pt x
        _ = M ^ (p - 1) * ((∑ x : G, h x) / (Fintype.card G : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ M ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left hh_sum hMp_nonneg
        _ = M ^ (p - 1) := mul_one _
    calc
      ((∑ x : G, |h x| ^ p) / (Fintype.card G : ℝ)) ^ p⁻¹
          ≤ (M ^ (p - 1)) ^ p⁻¹ := by gcongr
      _ = M ^ ((p - 1) * p⁻¹) := by rw [← Real.rpow_mul hM_nonneg]
      _ = M ^ (1 - p⁻¹) := by
        congr 1
        rw [sub_mul, one_mul, mul_inv_cancel₀ hp_pos.ne']

  have h_abs : |(∑ x ∈ A', d x) / (A'.card : ℝ)| ≤ (∑ x ∈ A', |d x|) / (A'.card : ℝ) := by
    rw [abs_div, abs_of_pos hA_pos]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _

  refine h_abs.trans ?_
  have hA_rpow : (A'.card : ℝ) ^ (1 - p⁻¹) / (A'.card : ℝ) = ((A'.card : ℝ) ^ p⁻¹)⁻¹ := by
    rw [Real.rpow_sub hA_pos, Real.rpow_one, div_div_cancel_left' hA_pos.ne']
  have hM_split :
      M ^ (1 - p⁻¹) =
        C_M ^ (1 - p⁻¹) * ((Fintype.card G : ℝ) / (B₁.card : ℝ)) ^ (1 - p⁻¹) :=
    Real.mul_rpow hCM (div_nonneg hG_pos.le hB_pos.le)
  have h_ratio_cancel :
      ((Fintype.card G : ℝ) / (A'.card : ℝ)) ^ p⁻¹ *
          ((Fintype.card G : ℝ) / (B₁.card : ℝ)) ^ (1 - p⁻¹) =
        ((B₁.card : ℝ) / (A'.card : ℝ)) ^ p⁻¹ *
          ((Fintype.card G : ℝ) / (B₁.card : ℝ)) := by
    have h1 : (Fintype.card G : ℝ) / (A'.card : ℝ) =
        ((B₁.card : ℝ) / (A'.card : ℝ)) * ((Fintype.card G : ℝ) / (B₁.card : ℝ)) := by
      field_simp
    rw [h1, Real.mul_rpow (div_nonneg hB_pos.le hA_pos.le) (div_nonneg hG_pos.le hB_pos.le),
      mul_assoc, ← Real.rpow_add (div_pos hG_pos hB_pos), add_sub_cancel, Real.rpow_one]

  calc
    (∑ x ∈ A', |d x|) / (A'.card : ℝ)
        ≤ ((A'.card : ℝ) ^ (1 - p⁻¹) * ((Fintype.card G : ℝ) ^ p⁻¹ * haarLpNorm p d)) /
            (A'.card : ℝ) := by
      rw [← h_lp_d]
      gcongr
    _ = ((Fintype.card G : ℝ) / (A'.card : ℝ)) ^ p⁻¹ * haarLpNorm p d := by
      rw [Real.div_rpow hG_pos.le hA_pos.le]
      have : (A'.card : ℝ) ^ (1 - p⁻¹) * ((Fintype.card G : ℝ) ^ p⁻¹ * haarLpNorm p d) /
          (A'.card : ℝ) =
          ((A'.card : ℝ) ^ (1 - p⁻¹) / (A'.card : ℝ)) *
            (Fintype.card G : ℝ) ^ p⁻¹ * haarLpNorm p d := by ring
      rw [this, hA_rpow, div_eq_mul_inv]
      ring
    _ ≤ ((Fintype.card G : ℝ) / (A'.card : ℝ)) ^ p⁻¹ * (δ * M ^ (1 - p⁻¹)) := by
      gcongr
      exact h_approx.trans (mul_le_mul_of_nonneg_left h_lp_h hδ)
    _ = δ * C_M ^ (1 - p⁻¹) *
          (((Fintype.card G : ℝ) / (A'.card : ℝ)) ^ p⁻¹ *
            ((Fintype.card G : ℝ) / (B₁.card : ℝ)) ^ (1 - p⁻¹)) := by
      rw [hM_split]
      ring
    _ = δ * ((B₁.card : ℝ) / (A'.card : ℝ)) ^ p⁻¹ * C_M ^ (1 - p⁻¹) *
          ((Fintype.card G : ℝ) / (B₁.card : ℝ)) := by
      rw [h_ratio_cancel]
      ring

end BohrVolumeCancellation

section PigeonholeAndPeriodicity

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- **Pillar 3 (`croot_sisask_bohr_pigeonhole`):**
Given `A₂, B₇ ⊆ G` with `(A₂ + B₇).card ≤ K * A₂.card` (`A₂, B₇` nonempty, `1 ≤ K`), and a set
`𝒢 ⊆ A₂^m` of good tuples satisfying `A₂.card ^ m ≤ 2 * 𝒢.card`, there exists a center
`w : Fin m → G` in `(A₂ + B₇)^m` whose fiber
`X₀ = B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)`
is nonempty and satisfies `B₇.card ≤ 2 * K ^ m * X₀.card`. -/
theorem croot_sisask_bohr_pigeonhole
    (m : ℕ) (A₂ B₇ : Finset G) (hA₂ : A₂.Nonempty) (hB₇ : B₇.Nonempty)
    (K : ℝ) (_hK : (1 : ℝ) ≤ K)
    (h_doub : ((A₂ + B₇).card : ℝ) ≤ K * (A₂.card : ℝ))
    (𝒢 : Finset (Fin m → G))
    (h𝒢_sub : ∀ a ∈ 𝒢, ∀ i : Fin m, a i ∈ A₂)
    (h𝒢_large : ((A₂.card : ℝ) ^ m) ≤ 2 * (𝒢.card : ℝ)) :
    ∃ w ∈ Fintype.piFinset (fun _ : Fin m => A₂ + B₇),
      let X₀ := B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)
      X₀.Nonempty ∧ (B₇.card : ℝ) ≤ 2 * K ^ m * (X₀.card : ℝ) := by
  let W : Finset (Fin m → G) := Fintype.piFinset (fun _ : Fin m => A₂ + B₇)
  have hW_ne : W.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA₂
    obtain ⟨b₀, hb₀⟩ := hB₇
    refine ⟨fun _ => a₀ + b₀, ?_⟩
    exact Fintype.mem_piFinset.mpr fun _ => Finset.add_mem_add ha₀ hb₀

  have h_sum_fibers :
      (B₇.card * 𝒢.card : ℕ) =
        ∑ w ∈ W, (B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)).card := by
    rw [← Finset.card_product]
    have h_part :
        (B₇ ×ˢ 𝒢).card =
          ∑ w ∈ W, ((B₇ ×ˢ 𝒢).filter (fun p => (fun i => p.2 i + p.1) = w)).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hx, ha⟩
      exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
        Finset.add_mem_add (h𝒢_sub p.2 ha i) hx)
    rw [h_part]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨hx, ha⟩, hw_eq⟩
      refine ⟨hx, ?_⟩
      have h_sub : (fun i => w i - p.1) = p.2 := by
        funext i
        have hi : p.2 i + p.1 = w i := congr_fun hw_eq i
        rw [← hi, add_sub_cancel_right]
      rwa [h_sub]
    · intro p₁ hp₁ p₂ hp₂ h_eq
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      ext
      · exact h_eq
      · rename_i i
        have h1 : p₁.2 i + p₁.1 = w i := congr_fun hp₁.2 i
        have h2 : p₂.2 i + p₂.1 = w i := congr_fun hp₂.2 i
        rw [h_eq] at h1
        exact add_right_cancel (h1.trans h2.symm)
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨(x, fun i => w i - x), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hx.1, hx.2⟩, ?_⟩
      funext i
      simp

  have h_exists : ∃ w ∈ W,
      ((B₇.card * 𝒢.card : ℕ) : ℝ) ≤ (W.card : ℝ) *
        ((B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)).card : ℝ) := by
    by_contra! h_lt
    have h_strict : ∑ w ∈ W, ((B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)).card : ℝ) <
        ∑ _w ∈ W, ((B₇.card * 𝒢.card : ℕ) : ℝ) / (W.card : ℝ) := by
      have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
      refine Finset.sum_lt_sum_of_nonempty hW_ne fun w hw => ?_
      rw [lt_div_iff₀ hW_pos, mul_comm]
      exact h_lt w hw
    have h_sum_div : ∑ _w ∈ W, ((B₇.card * 𝒢.card : ℕ) : ℝ) / (W.card : ℝ) =
        ((B₇.card * 𝒢.card : ℕ) : ℝ) := by
      have hW_ne0 : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_ne.card_ne_zero
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hW_ne0]
    rw [h_sum_div] at h_strict
    have h_eq_real : ((B₇.card * 𝒢.card : ℕ) : ℝ) =
        ∑ w ∈ W, ((B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)).card : ℝ) := by
      exact_mod_cast h_sum_fibers
    linarith

  obtain ⟨w, hwW, hw_ineq⟩ := h_exists
  refine ⟨w, hwW, ?_⟩
  dsimp only
  set X₀ := B₇.filter (fun x => (fun i => w i - x) ∈ 𝒢)
  have hW_card : (W.card : ℝ) ≤ K ^ m * ((A₂.card : ℝ) ^ m) := by
    have hc : W.card = (A₂ + B₇).card ^ m := by simp [W, Fintype.card_piFinset]
    calc
      (W.card : ℝ) = ((A₂ + B₇).card : ℝ) ^ m := by exact_mod_cast hc
      _ ≤ (K * (A₂.card : ℝ)) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_doub m
      _ = K ^ m * ((A₂.card : ℝ) ^ m) := mul_pow _ _ _

  have hA2m_pos : (0 : ℝ) < (A₂.card : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hA₂.card_pos) m
  have h_bound : (B₇.card : ℝ) ≤ 2 * K ^ m * (X₀.card : ℝ) := by
    have h1 : (B₇.card : ℝ) * ((A₂.card : ℝ) ^ m) ≤
        2 * (K ^ m * ((A₂.card : ℝ) ^ m)) * (X₀.card : ℝ) := by
      calc
        (B₇.card : ℝ) * ((A₂.card : ℝ) ^ m)
            ≤ (B₇.card : ℝ) * (2 * (𝒢.card : ℝ)) := by gcongr
        _ = 2 * ((B₇.card * 𝒢.card : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * ((W.card : ℝ) * (X₀.card : ℝ)) := by gcongr
        _ ≤ 2 * ((K ^ m * ((A₂.card : ℝ) ^ m)) * (X₀.card : ℝ)) := by gcongr
        _ = 2 * (K ^ m * ((A₂.card : ℝ) ^ m)) * (X₀.card : ℝ) := by ring
    nlinarith
  refine ⟨?_, h_bound⟩
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hX0_zero : (X₀.card : ℝ) = 0 := by simp [h_empty]
  have hB7_pos : (0 : ℝ) < (B₇.card : ℝ) := Nat.cast_pos.mpr hB₇.card_pos
  have h_le_zero : (B₇.card : ℝ) ≤ 0 := by
    calc
      (B₇.card : ℝ) ≤ 2 * K ^ m * (X₀.card : ℝ) := h_bound
      _ = 0 := by rw [hX0_zero, mul_zero]
  linarith

omit [DecidableEq G] in
/-- **Pillar 4 (`almost_period_diff_bound`):**
Translation-invariant `L^p(G)` Minkowski triangle inequality (`p ≥ 1`): if `gw(y + x₁)` and
`gw(y + x₂)` both approximate `g(y)` in `L^p(G)` within `ε₀`, then shifting `g` by `x₂ - x₁`
changes `g` in `L^p(G)` by at most `2 * ε₀`. -/
theorem almost_period_diff_bound
    [DecidableEq G] [Nonempty G]
    (p ε₀ : ℝ) (hp : 1 ≤ p)
    (g gw : G → ℝ) (x₁ x₂ : G)
    (hx₁ : haarLpNorm p (fun y => gw (y + x₁) - g y) ≤ ε₀)
    (hx₂ : haarLpNorm p (fun y => gw (y + x₂) - g y) ≤ ε₀) :
    haarLpNorm p (fun y => g (y + (x₂ - x₁)) - g y) ≤ 2 * ε₀ := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hx₁_shift : haarLpNorm p (fun y => g (y + (x₂ - x₁)) - gw (y + x₂)) ≤ ε₀ := by
    have h_eq : haarLpNorm p (fun y => g (y + (x₂ - x₁)) - gw (y + x₂)) =
        haarLpNorm p (fun y => gw (y + x₁) - g y) := by
      unfold haarLpNorm
      congr 2
      refine Fintype.sum_equiv (Equiv.addRight (x₂ - x₁)) _ _ fun y => ?_
      have hy : y + (x₂ - x₁) + x₁ = y + x₂ := by abel
      dsimp
      rw [hy, abs_sub_comm]
    rwa [h_eq]

  let u : G → ℝ := fun y => |g (y + (x₂ - x₁)) - gw (y + x₂)|
  let v : G → ℝ := fun y => |gw (y + x₂) - g y|
  have h_mink := Real.Lp_add_le Finset.univ u v hp
  have hu_abs : ∀ y : G, |u y| = u y := fun y => abs_abs _
  have hv_abs : ∀ y : G, |v y| = v y := fun y => abs_abs _
  simp_rw [hu_abs, hv_abs] at h_mink

  have h_pt : ∀ y : G, |g (y + (x₂ - x₁)) - g y| ≤ u y + v y := fun y =>
    abs_sub_le (g (y + (x₂ - x₁))) (gw (y + x₂)) (g y)

  have h_sum_le :
      (∑ y : G, |g (y + (x₂ - x₁)) - g y| ^ p) ^ (1 / p) ≤
        (∑ y : G, u y ^ p) ^ (1 / p) + (∑ y : G, v y ^ p) ^ (1 / p) := by
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    refine le_trans ?_ h_mink
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun y _ => ?_)
      (one_div_nonneg.mpr hp_pos.le)
    have huv_nonneg : 0 ≤ u y + v y := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg huv_nonneg]
    exact Real.rpow_le_rpow (abs_nonneg _) (h_pt y) hp_pos.le

  have h_scale : ∀ f : G → ℝ,
      ((∑ y : G, |f y| ^ p) ^ (1 / p)) / ((Fintype.card G : ℝ) ^ (1 / p)) = haarLpNorm p f := by
    intro f
    unfold haarLpNorm
    rw [one_div, ← Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      hG_pos.le]

  calc
    haarLpNorm p (fun y => g (y + (x₂ - x₁)) - g y)
        = ((∑ y : G, |g (y + (x₂ - x₁)) - g y| ^ p) ^ (1 / p)) /
            ((Fintype.card G : ℝ) ^ (1 / p)) := (h_scale _).symm
    _ ≤ ((∑ y : G, u y ^ p) ^ (1 / p) + (∑ y : G, v y ^ p) ^ (1 / p)) /
          ((Fintype.card G : ℝ) ^ (1 / p)) := by gcongr
    _ = ((∑ y : G, |g (y + (x₂ - x₁)) - gw (y + x₂)| ^ p) ^ (1 / p)) /
          ((Fintype.card G : ℝ) ^ (1 / p)) +
        ((∑ y : G, |gw (y + x₂) - g y| ^ p) ^ (1 / p)) /
          ((Fintype.card G : ℝ) ^ (1 / p)) := by
      rw [add_div]
    _ = haarLpNorm p (fun y => g (y + (x₂ - x₁)) - gw (y + x₂)) +
          haarLpNorm p (fun y => gw (y + x₂) - g y) := by
      rw [h_scale, h_scale]
    _ ≤ ε₀ + ε₀ := add_le_add hx₁_shift hx₂
    _ = 2 * ε₀ := by ring

end PigeonholeAndPeriodicity

section RademacherKhintchine

/-- Odd double factorial `(2r - 1)!! = ∏_{k < r} (2k + 1)`. -/
def prodOdd (r : ℕ) : ℕ :=
  ∏ k ∈ Finset.range r, (2 * k + 1)

lemma prodOdd_succ (r : ℕ) : prodOdd (r + 1) = prodOdd r * (2 * r + 1) :=
  Finset.prod_range_succ _ r

lemma prodOdd_le_pow (r : ℕ) : prodOdd r ≤ (2 * r) ^ r := by
  calc
    prodOdd r = ∏ k ∈ Finset.range r, (2 * k + 1) := rfl
    _ ≤ ∏ _k ∈ Finset.range r, (2 * r) := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk => ?_
      have hlt : k < r := Finset.mem_range.mp hk
      omega
    _ = (2 * r) ^ r := by simp [Finset.prod_const]

lemma two_pow_mul_fact_le (n : ℕ) : 2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, pow_succ', Nat.factorial_succ]
    calc
      2 * 2 ^ n * ((n + 1) * n.factorial)
          = (2 * n + 2) * 1 * (2 ^ n * n.factorial) := by ring
      _ ≤ (2 * n + 1 + 1) * (2 * n + 1) * (2 * n).factorial := by
        refine Nat.mul_le_mul ?_ ih
        refine Nat.mul_le_mul ?_ (by omega)
        omega
      _ = (2 * n + 1 + 1) * ((2 * n + 1) * (2 * n).factorial) := by ring

lemma fact_two_mul_eq (n : ℕ) : (2 * n).factorial = prodOdd n * (2 ^ n * n.factorial) := by
  induction n with
  | zero => simp [prodOdd]
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, ih, prodOdd_succ, pow_succ',
      Nat.factorial_succ]
    ring

lemma choose_two_mul_mul_prodOdd_le {r j : ℕ} (hj : j ≤ r) :
    Nat.choose (2 * r) (2 * j) * prodOdd (r - j) ≤ prodOdd r * Nat.choose r j := by
  let D : ℕ := (2 * j).factorial * (2 ^ (r - j) * (r - j).factorial)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (Nat.factorial_pos _)
      (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos _))
  refine Nat.le_of_mul_le_mul_right ?_ hD_pos
  have hsub2 : 2 * r - 2 * j = 2 * (r - j) := by omega
  have hadd : j + (r - j) = r := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * r by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial hj
  calc
    Nat.choose (2 * r) (2 * j) * prodOdd (r - j) * D
        = Nat.choose (2 * r) (2 * j) * (2 * j).factorial *
            (prodOdd (r - j) * (2 ^ (r - j) * (r - j).factorial)) := by dsimp [D]; ring
    _ = Nat.choose (2 * r) (2 * j) * (2 * j).factorial * (2 * r - 2 * j).factorial := by
      rw [← fact_two_mul_eq (r - j), hsub2]
    _ = (2 * r).factorial := hc1
    _ = prodOdd r * (2 ^ r * r.factorial) := fact_two_mul_eq r
    _ = prodOdd r * ((2 ^ j * 2 ^ (r - j)) *
          (Nat.choose r j * j.factorial * (r - j).factorial)) := by
      rw [← hc2, ← pow_add, hadd]
    _ = prodOdd r * Nat.choose r j * (2 ^ j * j.factorial) *
          (2 ^ (r - j) * (r - j).factorial) := by ring
    _ ≤ prodOdd r * Nat.choose r j * (2 * j).factorial *
          (2 ^ (r - j) * (r - j).factorial) := by
      gcongr
      exact two_pow_mul_fact_le j
    _ = prodOdd r * Nat.choose r j * D := by dsimp [D]; ring

lemma sum_range_two_mul_succ (r : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * r + 1), f k =
      (∑ j ∈ Finset.range (r + 1), f (2 * j)) + (∑ j ∈ Finset.range r, f (2 * j + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => f (2 * j)) (r + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) r]
    have h1 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    rw [h1]
    ring

lemma two_point_even_binom (r : ℕ) (S a : ℝ) :
    ((S + a) ^ (2 * r) + (S - a) ^ (2 * r)) / 2 =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose (2 * r) (2 * j) : ℝ) * S ^ (2 * (r - j)) * a ^ (2 * j) := by
  have h_pos := add_pow a S (2 * r)
  have h_neg := add_pow (-a) S (2 * r)
  have h_sa : S + a = a + S := add_comm S a
  have h_sma : S - a = -a + S := by ring
  rw [h_sa, h_sma, h_pos, h_neg, ← Finset.sum_add_distrib, Finset.sum_div,
    sum_range_two_mul_succ]
  have h_odd_zero :
      ∑ j ∈ Finset.range r,
        (a ^ (2 * j + 1) * S ^ (2 * r - (2 * j + 1)) * (Nat.choose (2 * r) (2 * j + 1) : ℝ) +
          (-a) ^ (2 * j + 1) * S ^ (2 * r - (2 * j + 1)) * (Nat.choose (2 * r) (2 * j + 1) : ℝ)) /
            2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hneg_odd : (-a) ^ (2 * j + 1) = -(a ^ (2 * j + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [hneg_odd]
    ring
  rw [h_odd_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub2 : 2 * r - 2 * j = 2 * (r - j) := by omega
  have hneg_even : (-a) ^ (2 * j) = a ^ (2 * j) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [hneg_even, hsub2]
  ring

/-- Rademacher signed sum `∑_{i : Fin m} (± c_i)` indexed by `ε : Fin m → Bool`. -/
def radSum {m : ℕ} (c : Fin m → ℝ) (ε : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, if ε i then c i else -c i

/-- **Pillar 5 (`rademacher_even_khintchine`):**
Exact Gaussian-constant Khintchine inequality for all even moments `2 * r`:
`𝔼_{ε ∈ {±1}^m} (∑ ± c_i)^(2r) ≤ (2r - 1)!! * (∑ c_i^2)^r ≤ (2r)^r * (∑ c_i^2)^r`. -/
theorem rademacher_even_khintchine (m r : ℕ) (c : Fin m → ℝ) :
    (∑ ε : Fin m → Bool, (radSum c ε) ^ (2 * r)) / (2 ^ m : ℝ) ≤
      (prodOdd r : ℝ) * (∑ i : Fin m, (c i) ^ 2) ^ r ∧
    (∑ ε : Fin m → Bool, (radSum c ε) ^ (2 * r)) / (2 ^ m : ℝ) ≤
      ((2 * r : ℝ) ^ r) * (∑ i : Fin m, (c i) ^ 2) ^ r := by
  have h_tight :
      (∑ ε : Fin m → Bool, (radSum c ε) ^ (2 * r)) / (2 ^ m : ℝ) ≤
        (prodOdd r : ℝ) * (∑ i : Fin m, (c i) ^ 2) ^ r := by
    induction m generalizing r with
    | zero =>
      cases r with
      | zero => simp [radSum, prodOdd]
      | succ r => simp [radSum, prodOdd]
    | succ m ih =>
      let c_init : Fin m → ℝ := fun i => c i.castSucc
      let a : ℝ := c (Fin.last m)
      -- Split `ε : Fin (m + 1) → Bool` into `(ε_last : Bool) × (ε_init : Fin m → Bool)`.
      have h_split :
          ∑ ε : Fin (m + 1) → Bool, (radSum c ε) ^ (2 * r) =
            ∑ ε₀ : Fin m → Bool, ((radSum c_init ε₀ + a) ^ (2 * r) +
              (radSum c_init ε₀ - a) ^ (2 * r)) := by
        let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
          Fin.snocEquiv (fun _ => Bool)
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp only [Fintype.univ_bool, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
          Finset.sum_singleton]
        rw [Finset.sum_add_distrib]
        have h_true : ∀ ε₀ : Fin m → Bool, radSum c (e (true, ε₀)) = radSum c_init ε₀ + a := by
          intro ε₀
          unfold radSum
          rw [Fin.sum_univ_castSucc]
          simp [e, c_init, a]
        have h_false : ∀ ε₀ : Fin m → Bool, radSum c (e (false, ε₀)) = radSum c_init ε₀ - a := by
          intro ε₀
          unfold radSum
          rw [Fin.sum_univ_castSucc]
          simp [e, c_init, a, sub_eq_add_neg]
        simp_rw [h_true, h_false]
      have h_pow_div :
          (∑ ε : Fin (m + 1) → Bool, (radSum c ε) ^ (2 * r)) / (2 ^ (m + 1) : ℝ) =
            (∑ ε₀ : Fin m → Bool,
              (((radSum c_init ε₀ + a) ^ (2 * r) + (radSum c_init ε₀ - a) ^ (2 * r)) / 2)) /
                (2 ^ m : ℝ) := by
        rw [h_split, pow_succ, ← Finset.sum_div]
        ring
      rw [h_pow_div]
      simp_rw [two_point_even_binom r _ a]
      rw [Finset.sum_comm, Finset.sum_div]
      have h_each : ∀ j ∈ Finset.range (r + 1),
          (∑ ε₀ : Fin m → Bool,
            (Nat.choose (2 * r) (2 * j) : ℝ) * (radSum c_init ε₀) ^ (2 * (r - j)) * a ^ (2 * j)) /
              (2 ^ m : ℝ) ≤
            (prodOdd r : ℝ) * ((Nat.choose r j : ℝ) *
              (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j) := by
        intro j hj
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h_pull :
            (∑ ε₀ : Fin m → Bool,
              (Nat.choose (2 * r) (2 * j) : ℝ) * (radSum c_init ε₀) ^ (2 * (r - j)) * a ^ (2 * j)) /
                (2 ^ m : ℝ) =
              (Nat.choose (2 * r) (2 * j) : ℝ) * (a ^ 2) ^ j *
                ((∑ ε₀ : Fin m → Bool, (radSum c_init ε₀) ^ (2 * (r - j))) / (2 ^ m : ℝ)) := by
          have ha2 : a ^ (2 * j) = (a ^ 2) ^ j := pow_mul a 2 j
          simp_rw [ha2, mul_comm _ ((a ^ 2) ^ j), ← mul_assoc, mul_comm ((a ^ 2) ^ j) _,
            mul_assoc, ← Finset.mul_sum, mul_div_assoc]
        rw [h_pull]
        have ih_sub := ih (r - j) c_init
        have h_nonneg_front : 0 ≤ (Nat.choose (2 * r) (2 * j) : ℝ) * (a ^ 2) ^ j := by positivity
        have h_coeff : (Nat.choose (2 * r) (2 * j) : ℝ) * (prodOdd (r - j) : ℝ) ≤
            (prodOdd r : ℝ) * (Nat.choose r j : ℝ) := by
          exact_mod_cast choose_two_mul_mul_prodOdd_le hj_le
        have h_sq_nonneg : 0 ≤ (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j := by
          positivity
        calc
          (Nat.choose (2 * r) (2 * j) : ℝ) * (a ^ 2) ^ j *
              ((∑ ε₀ : Fin m → Bool, (radSum c_init ε₀) ^ (2 * (r - j))) / (2 ^ m : ℝ))
              ≤ (Nat.choose (2 * r) (2 * j) : ℝ) * (a ^ 2) ^ j *
                  ((prodOdd (r - j) : ℝ) * (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j)) :=
            mul_le_mul_of_nonneg_left ih_sub h_nonneg_front
          _ = ((Nat.choose (2 * r) (2 * j) : ℝ) * (prodOdd (r - j) : ℝ)) *
                ((∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j) := by ring
          _ ≤ ((prodOdd r : ℝ) * (Nat.choose r j : ℝ)) *
                ((∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j) :=
            mul_le_mul_of_nonneg_right h_coeff h_sq_nonneg
          _ = (prodOdd r : ℝ) * ((Nat.choose r j : ℝ) *
                (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j) := by ring
      calc
        ∑ j ∈ Finset.range (r + 1),
            (∑ ε₀ : Fin m → Bool,
              (Nat.choose (2 * r) (2 * j) : ℝ) * (radSum c_init ε₀) ^ (2 * (r - j)) *
                a ^ (2 * j)) / (2 ^ m : ℝ)
            ≤ ∑ j ∈ Finset.range (r + 1),
                (prodOdd r : ℝ) * ((Nat.choose r j : ℝ) *
                  (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (a ^ 2) ^ j) :=
          Finset.sum_le_sum h_each
        _ = (prodOdd r : ℝ) * ∑ j ∈ Finset.range (r + 1),
              (a ^ 2) ^ j * (∑ i : Fin m, (c_init i) ^ 2) ^ (r - j) * (Nat.choose r j : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = (prodOdd r : ℝ) * (a ^ 2 + ∑ i : Fin m, (c_init i) ^ 2) ^ r := by
          rw [← add_pow (a ^ 2) (∑ i : Fin m, (c_init i) ^ 2) r]
        _ = (prodOdd r : ℝ) * (∑ i : Fin (m + 1), (c i) ^ 2) ^ r := by
          rw [Fin.sum_univ_castSucc]
          simp [c_init, a, add_comm]

  refine ⟨h_tight, h_tight.trans ?_⟩
  have h_po : (prodOdd r : ℝ) ≤ ((2 * r : ℝ) ^ r) := by exact_mod_cast prodOdd_le_pow r
  have h_sq_pos : 0 ≤ (∑ i : Fin m, (c i) ^ 2) ^ r := by positivity
  exact mul_le_mul_of_nonneg_right h_po h_sq_pos

end RademacherKhintchine

#print axioms caseA_reassociation_and_truncation
#print axioms bohr_volume_cancellation_holder
#print axioms croot_sisask_bohr_pigeonhole
#print axioms almost_period_diff_bound
#print axioms rademacher_even_khintchine

end Erdos142.U1CaseA
