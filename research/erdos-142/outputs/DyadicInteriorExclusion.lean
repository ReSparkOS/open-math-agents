import DyadicHeightBarrier
import Mathlib.Analysis.SpecificLimits.Basic

/-! Strict sublevels of an arbitrary midpoint-convex height include positive
barycentric mixtures with a point surrounded by the same strict sublevel. -/
namespace DyadicInteriorExclusion
open Filter Topology
open DyadicHeightBarrier

private theorem blend_eq (x y : Pt) (t : ℝ) :
    blend x y t = (1-t) • x+t • y := by
  ext <;> rfl

private noncomputable def num (t : ℝ) (n : ℕ) : ℕ := ⌊t*(2:ℝ)^n⌋₊
private noncomputable def frac (t : ℝ) (n : ℕ) : ℝ := (num t n : ℝ)/(2:ℝ)^n

private theorem frac_lim {t : ℝ} (h : 0≤t) :
    Tendsto (frac t) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

private theorem num_le {t : ℝ} (h : t≤1) (n : ℕ) : num t n≤2^n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) h

/-- An open patch at one vertex and midpoint closure suffice for a strictly
positive barycentric mixture. Neither the set nor a height needs to be measurable. -/
theorem barycentric_mem {S : Set Pt}
    (mid : ∀ x y, x∈S → y∈S → blend x y (1/2)∈S)
    {U W B q : Pt} (hU : U∈S) (hW : W∈S) (hB : S ∈ 𝓝 B)
    {u v w : ℝ} (hs : u+v+w=1) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hQ : q=u • U+v • W+w • B) : q∈S := by
  let r : ℝ := v/(u+v)
  have huv : 0<u+v := by positivity
  have rp : 0<r := div_pos hv huv
  have rle : r≤1 := (div_le_one huv).2 (by linarith)
  have wle : w≤1 := by linarith
  let j : ℕ → Pt := fun n => blend U W (frac r n)
  let x := blend U W r
  have hj : Tendsto j atTop (𝓝 x) := by
    simp only [j,x,blend_eq]
    exact ((tendsto_const_nhds.sub (frac_lim rp.le)).smul tendsto_const_nhds).add
      ((frac_lim rp.le).smul tendsto_const_nhds)
  have eq₁ : (1-w) • x = u • U+v • W := by
    rw [show 1-w=u+v by linarith]
    simp only [x,blend_eq,smul_add,smul_smul,r]
    congr 1 <;> (congr 1; field_simp <;> ring)
  have formula : w⁻¹ • (q-(1-w) • x)=B := by
    rw [eq₁,hQ,add_sub_cancel_left,inv_smul_smul₀ hw.ne']
  let adjust : ℕ → Pt := fun n => (frac w n)⁻¹ • (q-(1-frac w n) • j n)
  have ha : Tendsto adjust atTop (𝓝 B) := by
    rw [← formula]
    exact ((frac_lim hw.le).inv₀ hw.ne').smul (tendsto_const_nhds.sub
      ((tendsto_const_nhds.sub (frac_lim hw.le)).smul hj))
  have evB : ∀ᶠ n in atTop, adjust n∈S := ha hB
  have evpos : ∀ᶠ n in atTop, 0<frac w n :=
    (frac_lim hw.le).eventually (lt_mem_nhds hw)
  obtain ⟨n, hn, hnpos⟩ := (evB.and evpos).exists
  have hjn : j n∈S := dyadic mid hU hW n (num r n) (num_le rle n)
  have result := dyadic mid hjn hn n (num w n) (num_le wle n)
  change blend (j n) (adjust n) (frac w n)∈S at result
  simpa [blend_eq,adjust,smul_smul,hnpos.ne'] using result

/-- A strict height sublevel at two vertices and throughout a neighborhood of
the third excludes the opposing height level in the open barycentric triangle. -/
theorem strict_barycentric {T : Set Pt} (H : Pt → ℝ)
    (closed : ∀ x∈T, ∀ y∈T, blend x y (1/2)∈T)
    (gain : ∀ x∈T, ∀ y∈T, 2*H (blend x y (1/2))≤H x+H y)
    {U W B q : Pt} {level : ℝ} (hU : U∈T) (hW : W∈T)
    (lU : H U<level) (lW : H W<level) (hb : {p | p∈T ∧ H p<level} ∈ 𝓝 B)
    {u v w : ℝ} (hs : u+v+w=1) (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hQ : q=u • U+v • W+w • B) : H q<level := by
  have mid (x y : Pt) (lx : x∈T ∧ H x<level) (ly : y∈T ∧ H y<level) :
      blend x y (1/2) ∈ T ∧ H (blend x y (1/2))<level :=
    ⟨closed x lx.1 y ly.1, by linarith only [gain x lx.1 y ly.1,lx.2,ly.2]⟩
  exact (barycentric_mem mid ⟨hU,lU⟩ ⟨hW,lW⟩ hb hs hu hv hw hQ).2

#print axioms barycentric_mem
#print axioms strict_barycentric
end DyadicInteriorExclusion
